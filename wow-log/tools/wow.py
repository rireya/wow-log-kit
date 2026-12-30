#!/usr/bin/env python3
"""Warcraft Logs 로그 분석 도구. 파이썬 기본 기능만 쓴다. 조회만 한다.
윈도우는 python 대신 함께 들어 있는 tools/python/python.exe로 실행한다.

python tools/wow.py start                         준비가 됐는지 보고 다음 할 일이나 물어볼 만한 것을 알려준다
python tools/wow.py update                        새 버전 받기. start도 알아서 받는다(--off로 끄고 --on으로 켠다)
python tools/wow.py setup                         키 발급 화면과 키 파일(my/key.txt)을 연다
python tools/wow.py check                         키가 맞는지, 이번 시간 한도가 얼마나 남았는지
python tools/wow.py wait                          한도가 다시 찰 때까지 기다린다. 백그라운드로 실행한다
python tools/wow.py me <캐릭터> <서버>             내 캐릭터 등록. 여럿이면 이어 적는다 (한국 서버. 다른 지역은 --region us)
python tools/wow.py forget <캐릭터>                등록에서 빼기
python tools/wow.py recent [--n 10]               내 캐릭터가 나온 최근 공개 로그
python tools/wow.py week                          이번 주 종합: 네임드별 성적과 지난주 점수, 가장 아쉬운 킬 하나를 남과 비교
python tools/wow.py fights <로그>                  그날 모든 전투와, 가장 멀리 간 트라이의 리플레이 화면
python tools/wow.py death <로그> <전투>            내가 죽기 직전: 맞은 기술, 체력, 디버프 중첩, 내가 쓴 기술, 생존기를 쓴 시각
                                                  여러 전투는 21,30,41처럼 이어 적는다(6개까지). 전투 전체의 리플레이 화면도 만든다
python tools/wow.py compare <로그> <전투>          같은 전문화 유저 5명과 비교 (시전, 버프, 피해, 자원)
python tools/wow.py mechanic <로그> <전투> --id 1,2   그 기술을 잡은 공대 5곳과 비교 (맞은 횟수, 중첩, 해제, 차단)
                                                  한 구간만 보려면 --from 3:45 --to 4:30
python tools/wow.py replay <로그> <전투> --at 4:30  그때부터 보여주는 리플레이와, 그 순간의 자리, 딜 타겟, 힐 타겟
python tools/wow.py open [화면 파일]                앱에서 화면이 안 열릴 때 평소 쓰는 브라우저로 연다. 적지 않으면 마지막에 만든 화면
python tools/wow.py study <네임드> [--log <우리 로그>] [--from 4:00 --to 6:00]
                                                  공부할 재료: 잡은 공대 5곳의 기술 시각, 공생기와 외생기 분배, 도발, 블러드, 킬 리플레이
python tools/wow.py query <파일.graphql> [--vars JSON]  위에 없는 조회

<로그>는 주소나 코드, <전투>는 "울라텍 12트"(네임드별 트라이 번호), 로그 주소의 fight= 번호, last(마지막), best(가장 멀리 간 것).
week, fights, death, compare, mechanic은 답에 쓸 것만 짧게 준다. 자세한 기록과 표는 --more를 붙인다. 화면은 my/view에 만든다. 등록한 캐릭터가 여럿이면 그 전투에 나온 캐릭터를 알아서 찾는다. 하나만 보려면 --char <이름>.
"""
import contextlib
import io
import argparse, base64, collections, csv, glob, gzip, hashlib, json, math, os, pathlib, re, shutil, ssl, statistics, struct, subprocess, sys, threading, time, webbrowser, zlib
import urllib.error, urllib.parse, urllib.request
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MY = os.path.join(ROOT, "my")
KEY, TOKEN, CHAR, CACHE, METER, DONE, HISTORY = (os.path.join(MY, n) for n in ("key.txt", "token.json", "character.json", "cache", "limit.json", "done.json", "history.json"))
CLIENTS = "https://www.warcraftlogs.com/api/clients"
LOGIN = "https://www.warcraftlogs.com/oauth/token"
KIT = "https://raw.githubusercontent.com/rireya/wow-log-kit/main/"      # 새 버전을 받는 곳
API = "https://ko.warcraftlogs.com/api/v2/client"      # ko 주소는 기술과 네임드 이름을 한국어로 준다
LEVEL = {1: "공찾", 3: "일반", 4: "영웅", 5: "신화", 10: "쐐기"}
ROLE = {"tanks": "탱커", "healers": "힐러", "dps": "딜러"}
KEY_FORM = "# = 뒤에 붙여넣고 저장하세요. 이 파일은 다른 사람에게 보내지 마세요.\nClient ID=\nClient Secret=\n"
MELEE = {"Rogue", "Warrior", "Paladin", "DeathKnight", "DemonHunter", "Monk"}      # 딜러일 때 근접으로 보는 직업
MELEE_SPEC, RANGED_SPEC = {"Feral", "Enhancement", "Survival"}, {"Devourer"}
# 탱커가 직접 켜서 유지하는 방어 기술: 악마 쐐기, 뼈의 보호막, 무쇠가죽, 정의의 방패, 방패 올리기, 양조 수도사의 피해 감소 버프
GUARD = {("DemonHunter", "Vengeance"): 203819, ("DeathKnight", "Blood"): 195181, ("Druid", "Guardian"): 192081,
         ("Paladin", "Protection"): 132403, ("Warrior", "Protection"): 132404, ("Monk", "Brewmaster"): 215479}
# 공부할 때 보는 기술. 공생기(공대 전체의 피해를 줄임), 힐 쿨기, 외생기(남에게 걸어 주는 생존기), 도발, 블러드
SHARED = {31821, 62618, 98008, 97462, 51052, 196718, 374227, 207399, 414660, 271466}
HEALCD = {740, 64843, 108280, 115310, 388615, 363534, 265202, 472433, 421453, 370960, 359816, 322118, 325197, 15286, 200183, 197721, 443028, 108281, 114052}
GIVEN = {33206, 47788, 102342, 116849, 6940, 1022, 204018, 633, 357170, 3411, 53480}
TAUNT = {355, 56222, 6795, 62124, 115546, 185245}
LUST = {2825, 32182, 80353, 390386, 264667}
CLASSES = dict(enumerate("죽음의 기사,드루이드,사냥꾼,마법사,수도사,성기사,사제,도적,주술사,흑마법사,전사,악마 사냥꾼,기원사".split(","), 1))      # WCL의 직업 번호
CLASS_KR = dict(zip("DeathKnight,Druid,Hunter,Mage,Monk,Paladin,Priest,Rogue,Shaman,Warlock,Warrior,DemonHunter,Evoker".split(","), CLASSES.values()))
HEALER = {("Priest", "Holy"): "신사", ("Priest", "Discipline"): "수사", ("Druid", "Restoration"): "회드", ("Shaman", "Restoration"): "복술", ("Monk", "Mistweaver"): "운무",
          ("Paladin", "Holy"): "신기", ("Evoker", "Preservation"): "보존"}
WEEK = 7 * 86400
REFS = 5
SETTLED = 6 * 3600      # 끝난 지 이만큼(초) 지난 로그는 더 바뀌지 않는다고 보고 저장해 둔다
FRESH = 20 * 60         # 아직 더 붙을 수 있는 로그도 이만큼(초) 안에는 받은 전투를 다시 쓴다
RANK_DAYS = 7           # 순위표는 이만큼(일) 다시 쓴다
LIMITS = "rateLimitData{limitPerHour pointsSpentThisHour databaseLimitPerHour databasePointsSpentThisHour pointsResetIn}"
WEEK_COST = 300         # 종합 분석 한 번에 드는 점수(많이 들 때)
FEW = 600, 210          # 남은 조회 점수와 순위 조회 점수가 이보다 적으면 모자란다고 알린다. 한도는 WCL 계정 등급마다 달라 %로 정하지 않고, 늘 답에 함께 오는 값을 쓴다
CACHE_MB, VIEW_MB, PACKED, PAGE_KB = 300, 200, 8, 900


class Stop(Exception):
    """사용자에게 그대로 보여줄 안내."""


class BadKey(Stop):
    """키가 없거나 틀림."""


class Spent(Stop):
    """이번 시간의 한도를 다 씀. ranks가 참이면 다른 사람과 비교하는 순위 조회만 막힌 것."""
    ranks = False


# ---------- 조회 ----------

with_curl = False


def post(url, data, headers):
    global with_curl
    headers = {"User-Agent": "wow-log-kit", **headers}
    if with_curl:
        return curl(url, data, headers)
    try:
        with urllib.request.urlopen(urllib.request.Request(url, data=data, headers=headers), timeout=60 if data else 10) as r:
            return r.status, r.read().decode("utf-8")
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode("utf-8", "replace")
    except urllib.error.URLError as e:
        # 새 윈도우에는 인증서가 아직 없을 수 있다. 파이썬은 못 받아 오지만 윈도우 기본 curl은 받아서 확인한다
        if sys.platform == "win32" and isinstance(e.reason, ssl.SSLCertVerificationError):
            with_curl = True
            return curl(url, data, headers)
        raise Stop(f"{urllib.parse.urlsplit(url).netloc}에 연결하지 못함: {e.reason}")


def curl(url, data, headers):
    """키가 명령줄에 보이지 않게 설정은 표준 입력으로 넘긴다."""
    text = lambda v: '"' + v.replace("\\", "\\\\").replace('"', '\\"') + '"'
    conf = [f"url = {text(url)}"] + ([f"data-raw = {text(data.decode('ascii'))}"] if data else []) + [f"header = {text(k + ': ' + v)}" for k, v in headers.items()]
    exe = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "curl.exe") if sys.platform == "win32" else "curl"
    try:
        r = subprocess.run([exe, "-sS", "-m", "60", "-w", "\n%{http_code}", "-K", "-"], input="\n".join(conf).encode("ascii"), capture_output=True)
    except OSError as e:
        raise Stop(f"Warcraft Logs에 연결하지 못함: {e}")
    if r.returncode:
        raise Stop("Warcraft Logs에 연결하지 못함: " + r.stderr.decode("utf-8", "replace").strip()[-200:])
    body, code = r.stdout.decode("utf-8", "replace").rsplit("\n", 1)
    return int(code), body


def login():
    try:
        with open(KEY, encoding="utf-8-sig", errors="replace") as f:
            text = f.read()
    except FileNotFoundError:
        raise BadKey("키 파일이 없음. setup을 먼저 실행하세요")
    got = {k.strip().lower(): v.strip() for k, v in re.findall(r"^\s*(Client ID|Client Secret)\s*=(.*)$", text, re.M | re.I)}
    if not got.get("client id") or not got.get("client secret"):
        raise BadKey("my/key.txt에 Client ID와 Client Secret이 아직 비어 있음")
    basic = base64.b64encode(f"{got['client id']}:{got['client secret']}".encode()).decode()
    code, body = post(LOGIN, b"grant_type=client_credentials",
                      {"Authorization": "Basic " + basic, "Content-Type": "application/x-www-form-urlencoded"})
    if code == 429 or code >= 500:
        raise Stop(f"Warcraft Logs가 잠시 답하지 않음(HTTP {code})")
    if code != 200:
        raise BadKey(f"로그인 실패(HTTP {code}). my/key.txt의 두 값이 맞는지 확인하세요")
    d = json.loads(body)
    with open(TOKEN, "w", encoding="utf-8") as f:
        json.dump({"token": d["access_token"], "until": time.time() + d.get("expires_in", 3600) - 600}, f)
    return d["access_token"]


def token():
    try:
        with open(TOKEN, encoding="utf-8") as f:
            d = json.load(f)
        # 키를 새로 붙여넣었으면 예전 로그인은 버린다
        if d["until"] > time.time() and os.path.getmtime(TOKEN) >= os.path.getmtime(KEY):
            return d["token"]
    except (OSError, ValueError, KeyError):
        pass
    return login()


_token, _lock = None, threading.Lock()


_meter, _spent, _late = {}, None, []      # 이번 실행에서 받은 한도, 막혔으면 그 오류, 대신 쓴 예전 자료의 시각


def note(name, **v):
    """한도와 막힌 명령을 다음 실행에서도 알 수 있게 적어 둔다."""
    try:
        old = recall(name)
        old.update(v)
        os.makedirs(MY, exist_ok=True)
        part = f"{name}.{os.getpid()}"
        with open(part, "w", encoding="utf-8") as f:
            json.dump(old, f, ensure_ascii=False)
        os.replace(part, name)
    except OSError:
        pass


def recall(name):
    try:
        with open(name, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def left():
    """남은 한도: (%, 남은 점수, 다시 차는 때). 요청과 순위 중 적게 남은 쪽의 %를 쓴다. 모르면 None."""
    m = _meter or recall(METER)
    if not m.get("limit"):
        return None
    if m.get("until", 0) < time.time():      # 그새 다시 찼다
        return 100, m["limit"], None
    part = lambda used, limit: 100 * max(0, 1 - used / limit) if limit else 100
    return min(part(m["used"], m["limit"]), part(m["db"], m["dblimit"])), max(0, m["limit"] - m["used"]), m["until"]


def at_time(sec):
    """한국 시각. 예: 오후 1시 5분. 그때는 확실히 차 있게 분을 올린다"""
    t = time.gmtime(sec + 60 - sec % 60 + 9 * 3600)
    return ("늦어도 " if (_meter or recall(METER)).get("guess") else "") + f"{'오전' if t.tm_hour < 12 else '오후'} {t.tm_hour % 12 or 12}시" + (f" {t.tm_min}분" if t.tm_min else "")


def battery():
    """답의 맨 아래에 붙이는 한도 한 줄."""
    got = left()
    if not got:
        return ""
    pct, points, until = got
    if until is None:
        return f"🔋 로그 조회 한도 {bar(100)} 100% 남음"
    more = " · 종합 분석은 그 뒤에 하는 게 좋아요" if points < WEEK_COST else ""
    m = _meter or recall(METER)
    few = points < FEW[0] or m.get("dblimit") and m["dblimit"] - m["db"] < FEW[1]
    return f"{'🪫' if few else '🔋'} 로그 조회 한도 {bar(pct)} {pct:.0f}% 남음 · {at_time(until)}에 다시 가득 차요{more}"


def wcl(query, variables=None, meter=True):
    global _token, _spent
    if _spent and not _spent.ranks:      # 막힌 뒤에는 더 보내지 않는다
        raise _spent
    if meter:
        query = query.rstrip()[:-1] + " " + LIMITS + "}"
    with _lock:      # 여러 조회가 한꺼번에 로그인하지 않게 한다
        _token = _token or token()
    body = json.dumps({"query": query, "variables": variables or {}}).encode()
    for attempt in range(2):
        code, text = post(API, body, {"Authorization": "Bearer " + _token, "Content-Type": "application/json", "Accept": "application/json"})
        if code != 401 or attempt:
            break
        _token = login()
    if code == 429:
        _spent = Spent("이번 시간의 조회 한도를 다 씀")
        with _lock:
            m = {**recall(METER), **_meter}
            known = m.get("until", 0) > time.time()      # 언제 풀리는지 모르면 늦어도 한 시간 뒤로 본다
            _meter.update({"limit": m.get("limit") or 1, "used": 1e9, "dblimit": m.get("dblimit"), "db": m.get("db", 0),
                           "until": m["until"] if known else time.time() + 3600, "guess": m.get("guess", False) if known else True})
        raise _spent
    try:
        d = json.loads(text)
    except ValueError:
        raise Stop(f"Warcraft Logs가 알 수 없는 답을 줌(HTTP {code})")
    m = (d.get("data") or {}).get("rateLimitData")
    if m and "pointsResetIn" in m and "limitPerHour" in m:
        new = {"limit": m["limitPerHour"], "used": m["pointsSpentThisHour"], "dblimit": m.get("databaseLimitPerHour"), "db": m.get("databasePointsSpentThisHour", 0), "until": time.time() + m["pointsResetIn"], "guess": False}
        with _lock:      # 동시에 보낸 조회의 답이 뒤섞여 와도 가장 많이 쓴 값을 남긴다
            if new["used"] >= _meter.get("used", 0) or new["until"] > _meter.get("until", 0) + 600:
                _meter.update(new)
    if d.get("errors"):
        said = "; ".join(e.get("message", "?") for e in d["errors"])[:300]
        if "points remaining" in said.lower():
            _spent = Spent("이번 시간의 순위 조회 한도를 다 씀")
            _spent.ranks = True
            raise _spent
        raise Stop("조회 오류: " + said)
    if code != 200:
        raise Stop(f"조회 실패(HTTP {code})")
    return d["data"]


def kept(query, variables, days=None):
    """저장해 둔 답의 위치와 내용. 없거나 오래됐으면 내용은 None."""
    path = os.path.join(CACHE, hashlib.sha256(json.dumps([query, variables], sort_keys=True).encode()).hexdigest()[:32] + ".gz")
    try:
        if days is None or time.time() - os.path.getmtime(path) < days * 86400:
            with gzip.open(path, "rt", encoding="utf-8") as f:
                return path, json.load(f)
    except (OSError, ValueError, EOFError):
        pass
    return path, None


def keep(path, data):
    os.makedirs(CACHE, exist_ok=True)
    part = f"{path}.{os.getpid()}.{threading.get_ident()}"      # 쓰다가 멈춰도 반쪽 파일이 남지 않게 한다
    with gzip.open(part, "wt", encoding="utf-8", compresslevel=5) as f:
        json.dump(data, f, ensure_ascii=False)
    os.replace(part, path)


def stale(path):
    """막혔을 때 대신 쓸 예전 자료. 오래된 순위표나 아직 덜 올라온 로그라도 없는 것보다 낫다."""
    for p in (path, path[:-3] + ".live.gz"):
        try:
            with gzip.open(p, "rt", encoding="utf-8") as f:
                data = json.load(f)
            _late.append(os.path.getmtime(p))
            return data
        except (OSError, ValueError, EOFError):
            pass
    return None


def tidy():
    """저장한 로그와 화면이 너무 커지면 오래된 것부터 지운다. my/cache 안의 .gz와 my/view 안의 .html만 지운다."""
    for where, end, most in ((CACHE, ".gz", CACHE_MB), (os.path.join(MY, "view"), ".html", VIEW_MB)):
        try:
            files = sorted((e.stat().st_mtime, e.stat().st_size, e.path) for e in os.scandir(where) if e.is_file() and e.name.endswith(end))
        except OSError:
            continue
        total = sum(f[1] for f in files)
        for _, size, path in files:
            if total <= most * 1e6:
                break
            os.remove(path)
            total -= size


def ranks(query, variables):
    """순위표와 기술 이름 조회. 순위 조회 점수는 한도가 작아 일주일 동안 다시 쓴다."""
    path, data = kept(query, variables, RANK_DAYS)
    if data is None:
        try:
            data = wcl(query, variables)
        except Spent:
            data = stale(path)
            if data is None:
                raise
            return data
        keep(path, data)
    return data


def report(code, fields, **v):
    """로그 하나를 조회한다. 끝난 로그의 답은 저장해 두고 다시 쓴다.
    WCL이 가끔 오류 없이 빈 로그(전투 0개)를 준다. 그대로 저장하면 계속 틀리므로, 전투 목록을 늘 함께 받아 비었으면 다시 묻고 저장하지 않는다."""
    kinds = {"f": "[Int]", "s": "Float", "e": "Float", "p": "Int"}
    head = "".join(f",${k}:{kinds[k]}" for k in v)
    query, variables = "query($c:String!%s){reportData{report(code:$c){closed:endTime seen:fights(killType:Encounters){id} %s}}}" % (head, fields), {"c": code, **v}
    path, r = kept(query, variables)
    live = path[:-3] + ".live.gz"
    if r is None and "f" in v:      # 전투를 지정한 조회는 새 전투가 붙어도 답이 같다
        try:
            if time.time() - os.path.getmtime(live) < FRESH:
                with gzip.open(live, "rt", encoding="utf-8") as f:
                    r = json.load(f)
        except (OSError, ValueError, EOFError):
            pass
    if r is None:
        try:
            for rest in (1, 2, 0):
                r = wcl(query, variables)["reportData"]["report"]
                if r is None or r["seen"] or not rest:
                    break
                time.sleep(rest)
        except Spent:
            r = stale(path)
            if r is None:
                raise
            return r
        if r is None:
            raise Stop(f"{code}: 로그를 볼 수 없음. 비공개이거나 지워진 로그일 수 있음")
        if not r["seen"]:
            for k, v in (r.get("masterData") or {}).items():
                r["masterData"][k] = v or []
            return r
        # 올리는 중인 로그는 전투가 더 붙으므로 따로 저장하고, 전투 목록은 한도가 막혔을 때만 다시 쓴다
        keep(path if time.time() - r["closed"] / 1000 > SETTLED else live, r)
    return r


def events(code, fight, args, start, end):
    out = []
    while start is not None:
        e = report(code, "events(fightIDs:$f,%s,startTime:$s,endTime:$e,limit:10000){data nextPageTimestamp}" % args,
                   f=[fight], s=start, e=end)["events"]
        out += e["data"]
        start = e["nextPageTimestamp"]
    return out


# ---------- 공통 ----------

def code_of(text):
    m = re.search(r"reports/((?:a:)?[A-Za-z0-9]{16})", text) or re.fullmatch(r"((?:a:)?[A-Za-z0-9]{16})", text.strip())
    if not m:
        raise Stop(f"로그 주소나 코드를 알아볼 수 없음: {text}")
    return m[1]


def slain(x, names, actors):
    """죽인 기술. 평타면 누가 때렸는지 붙인다. 쫄에게 맞아 죽은 것과 보스에게 맞아 죽은 것은 다른 문제다."""
    i, foe = x.get("killingAbilityGameID"), actors.get(x.get("killerID"))
    return f"{foe} 평타" if i == 1 and foe else names.get(i, "알 수 없음") if i else "맞은 기록 없음(낙사일 수 있음)"


def clock(ms):
    s = max(0, ms) / 1000
    return f"{int(s // 60)}:{int(s % 60):02d}"


def day(ms):
    return time.strftime("%Y-%m-%d %H:%M", time.gmtime(ms / 1000 + 9 * 3600))


def man(v):
    return f"{v / 10000:,.1f}만" if abs(v) >= 10000 else f"{v:,.1f}"


def saved():
    """등록한 캐릭터 목록. 하나만 저장하던 예전 파일도 읽는다."""
    try:
        with open(CHAR, encoding="utf-8") as f:
            c = json.load(f)
    except (OSError, ValueError):
        return []
    return c if isinstance(c, list) else [c]


def characters(name=None):
    """볼 캐릭터들. 이름을 주면 그 하나, 없으면 등록한 모두."""
    got = saved()
    if name:
        name = name.split("-")[0]
        return [c for c in got if c["name"].lower() == name.lower()] or [{**{k: v for k, v in (got or [{}])[0].items() if k != "class"}, "name": name}]
    if not got:
        raise Stop("등록한 캐릭터가 없음. me <캐릭터> <서버>를 먼저 실행하세요")
    return got


def called(c):
    return f"{c['name']}-{c.get('server_name', c.get('server'))}" + (f" ({c['class']})" if c.get("class") else "")


def logs_of(c, limit, fields):
    """그 캐릭터가 나온 최근 공개 로그."""
    query = "query($n:String,$s:String,$r:String,$l:Int){characterData{character(name:$n,serverSlug:$s,serverRegion:$r){recentReports(limit:$l){data{%s}}}}}" % fields
    v = {"n": c["name"], "s": c.get("server"), "r": c.get("region"), "l": limit}
    path = kept(query, v, 0)[0]
    try:
        d = wcl(query, v)
        keep(path, d)
    except Spent:
        d = stale(path)
        if d is None:
            raise
    d = d["characterData"]["character"]
    return d["recentReports"]["data"] if d else []


_heads = {}


def head(code):
    """로그의 전투와 참가자. 볼 수 없는 로그는 빈 것으로 친다."""
    if code not in _heads:
        try:
            _heads[code] = report(code, """startTime masterData{actors(type:"Player"){id name}}
                  fights(killType:Encounters){id encounterID name difficulty kill fightPercentage startTime endTime friendlyPlayers}""")
        except Spent:
            raise
        except Stop:
            _heads[code] = {"startTime": 0, "masterData": {"actors": []}, "fights": []}
    return _heads[code]


def joined(code, name):
    """그 로그에서 그 캐릭터가 참가한 (전투, 캐릭터 번호)."""
    h = head(code)
    me = {x["id"] for x in h["masterData"]["actors"] if x["name"] == name}
    return [(f, min(me & set(f["friendlyPlayers"]))) for f in h["fights"] or [] if f["encounterID"] and me & set(f["friendlyPlayers"] or [])]


_char = None      # --char로 고른 캐릭터
_mine = set()     # 이번에 본 전투에 나온 내 캐릭터


def raid_fights(fs):
    """레이드 전투만. 쐐기만 있는 로그면 그대로 둔다. 옛날 레이드를 순식간에 잡은 것(1분 안)도 뺀다."""
    return [f for f in fs if f["difficulty"] in (1, 3, 4, 5) and not (f["kill"] and f["endTime"] - f["startTime"] < 60000)] or fs


def with_me(fs, actors):
    """내가 있던 전투만. 하나도 없으면(다른 공대의 로그) 그대로 둔다."""
    try:
        names = {c["name"] for c in characters(_char)}
    except Stop:
        return fs
    me = {x["id"] for x in actors if x["name"] in names}
    return [f for f in fs if me & set(f["friendlyPlayers"] or [])] or fs


def furthest(fs):
    """마지막에 간 네임드에서 가장 멀리 간 트라이. 잡았으면 잡은 트라이."""
    if not fs:
        raise Stop("이 로그에는 네임드 전투가 없음")
    same = [f for f in fs if (f["name"], f["difficulty"]) == (fs[-1]["name"], fs[-1]["difficulty"])]
    return min(same, key=lambda f: (0 if f["kill"] else f["fightPercentage"] or 100, f["startTime"] - f["endTime"]))


def which(code, say):
    """전투를 가리키는 말을 로그의 번호로 바꾼다. 번호(40), last, best, '23트'(마지막에 간 네임드), '울라텍 23트'."""
    say = str(say).strip()
    if say.isdigit():
        return int(say)
    r = report(code, """masterData{actors(type:"Player"){id name}} fights(killType:Encounters){id name difficulty kill fightPercentage startTime endTime friendlyPlayers}""")
    fs, actors = raid_fights(r["fights"]), r["masterData"]["actors"]
    if not fs:
        raise Stop("이 로그에는 네임드 전투가 없음")
    if say in ("last", "best"):
        fs = with_me(fs, actors)
        return fs[-1]["id"] if say == "last" else furthest(fs)["id"]
    m = re.fullmatch(r"(.*?)\s*(\d+)\s*트(?:라이)?", say)
    boss = (m[1] if m else say).replace(" ", "")
    level = next((k for k, v in LEVEL.items() if v in boss), None)
    boss = boss.replace(LEVEL.get(level, "\0"), "")
    same = [f for f in fs if boss in f["name"].replace(" ", "") and level in (None, f["difficulty"])]
    if not same:
        raise Stop(f"이 로그에 '{say}'가 없음. 있는 네임드: {', '.join(dict.fromkeys(f['name'] for f in fs))}")
    same = [f for f in same if (f["name"], f["difficulty"]) == (same[-1]["name"], same[-1]["difficulty"])]
    if not m:
        return furthest(with_me(same, actors))["id"]
    if not 1 <= int(m[2]) <= len(same):
        raise Stop(f"{same[0]['name']} {LEVEL.get(same[0]['difficulty'], '')}은(는) 이 로그에서 {len(same)}트까지 있음")
    return same[int(m[2]) - 1]["id"]


def nth(p):
    """그 네임드의 몇 번째 트라이인지. WCL의 전투 목록과 같은 번호다."""
    same = [f["id"] for f in p["all"] if (f["encounterID"], f["difficulty"]) == (p["f"]["encounterID"], p["f"]["difficulty"])]
    return f"{same.index(p['fight']) + 1}트" if p["fight"] in same else f"{p['fight']}번 전투"


def load(code, fight):
    """전투 하나의 기본 정보와 참가자."""
    fight = which(code, fight)
    r = report(code, """startTime masterData{actors{id name type subType petOwner} abilities{gameID name}}
      fights(fightIDs:$f){id encounterID name difficulty kill fightPercentage startTime endTime friendlyPlayers}
      all:fights(killType:Encounters){id encounterID difficulty} playerDetails(fightIDs:$f,includeCombatantInfo:true)""", f=[fight])
    if not r["fights"]:
        raise Stop(f"{fight}번 전투가 없음")
    f = r["fights"][0]
    who = {}
    for kind, rows in (r["playerDetails"]["data"].get("playerDetails") or {}).items():
        for p in rows:
            spec = (p.get("specs") or [{}])[0].get("spec")
            info = p.get("combatantInfo") or {}
            who[p["id"]] = {"name": p["name"], "role": ROLE.get(kind, "?"), "class": p["type"], "spec": spec, "ilvl": p.get("maxItemLevel") or 0,
                            "talents": {t["id"] for t in (info.get("talentTree") or [])} if isinstance(info, dict) else set()}
    return {"code": code, "fight": fight, "all": r.get("all") or [], "f": f, "who": who, "actors": {a["id"]: a for a in r["masterData"]["actors"]},
            "names": {**{a["gameID"]: a["name"] for a in r["masterData"]["abilities"]}, 1: "평타"}}


def mine(p, name, must=True):
    """그 전투에 나온 내 캐릭터의 번호. 이름 여럿을 주면 그중 나온 하나. must가 거짓이면 없을 때 None(공대만 본다)."""
    names = [name] if isinstance(name, str) else name
    got = [i for i, w in p["who"].items() if w["name"] in names]
    if not got and not must:
        return None
    if not got:
        raise Stop(f"{nth(p)}에서 {', '.join(names)} 캐릭터를 찾지 못함")
    if len(got) > 1:
        raise Stop(f"{', '.join(p['who'][i]['name'] for i in got)}: 내 캐릭터 이름이 둘 이상 나와 누구인지 알 수 없음. --char로 하나를 고르세요")
    _mine.update({p["who"][got[0]]["name"]} & ({c["name"] for c in saved()} | {_char}))
    return got[0]


def spoken(text):
    """결과의 "나", "내"를 캐릭터 이름으로 바꾼다. 그대로 두면 클로드가 자기 이야기를 하는 것처럼 읽힌다."""
    n = next(iter(_mine)) if len(_mine) == 1 else "내 캐릭터"
    tail = (ord(n[-1]) - 0xAC00) % 28 if "가" <= n[-1] <= "힣" else 0      # 받침이 있으면 0이 아니다
    for a, b in (("내가", "이" if tail else "가"), ("나는", "은" if tail else "는"), ("나를", "을" if tail else "를"), ("나와(?= (?:비교|같은|가장))", "과" if tail else "와"), ("내(?= (?!캐릭))", ""), ("나", "")):
        text = re.sub(rf"(?<![가-힣A-Za-z0-9]){a}(?![가-힣A-Za-z0-9])", lambda _: n + b, text)
    return text


def title(p):
    f = p["f"]
    end = "킬" if f["kill"] else f"전멸(남은 체력 {f['fightPercentage']:.0f}%)"
    return f"{f['name']} {LEVEL.get(f['difficulty'], f['difficulty'])} · {nth(p)} · {clock(f['endTime'] - f['startTime'])} · {end}\n로그: {link(p['code'], p['fight'])}"


def link(code, fight):
    return f"https://ko.warcraftlogs.com/reports/{code}?fight={fight}"


# ---------- 명령 ----------

# ---------- 그림 ----------
# 답에 그대로 옮기는 표다. 막대 길이와 색을 클로드가 어림하지 않게 여기서 정한다.

COPY = "\n== 답에 옮길 그림 (고른 것만, 글자와 링크를 바꾸지 말고 그대로)"
TAP = "항목을 누르면 내 기록, 보통 값을 누르면 비교한 사람의 기록이 열려요."
FOOT = "비교한 사람은 순위 상위 15~35%에서 템렙과 특성이 비슷한 사람들입니다. 공대마다 기믹 시각이 몇 초씩 다를 수 있습니다."
KEYS = "🟩 비슷 · 🟨 조금 적음 · 🟥 보통의 40% 미만 · ⬜ 다른 사람도 적게 쓴 구간"


def bar(pct):
    n = min(10, max(0, round(pct / 10)))
    return "█" * n + "░" * (10 - n)


def window(t0, begin, end):
    """링크가 전투의 한 구간만 열게 한다. t0은 로그 안에서 그 전투가 시작한 때, begin과 end는 전투 시각(ms)."""
    return f"&start={int(t0 + begin)}&end={int(t0 + end)}"


FACT, LINE, VIEW = "\x01", "\x02", "\x03"      # 줄 앞의 표시: 답을 쓸 때 볼 사실, 답에 붙일 줄, 화면 링크


def fact(*lines):
    """답을 쓰는 데 필요한 사실. 전체 결과(--more)에는 같은 내용이 있으므로 간단한 결과에만 나온다."""
    return "\n".join(FACT + x for x in lines if x)


def proof(*lines):
    """답에 그대로 붙일 근거 줄."""
    return "\n".join(LINE + "- " + x for x in lines if x)


def brief(text, more):
    """받아 적은 결과에서 간단한 것만 남긴다. 전체를 달라고 했으면 화면 링크만 뒤로 모은다."""
    rows = text.split("\n")
    pick = lambda k: list(dict.fromkeys(x[1:] for x in rows if x.startswith(k)))
    plain, facts, lines, views = "\n".join(x for x in rows if x[:1] not in (FACT, LINE, VIEW)).strip(), pick(FACT), pick(LINE), pick(VIEW)
    if more or not (facts or lines):
        return plain + ("\n\n== 화면\n" + "\n".join(views) if views else "")
    past = history(lines)
    return "\n".join(facts + past) + "\n\n== 답에 붙일 근거 (물음에 맞는 줄만 골라 글자와 링크를 그대로)\n" + "\n".join(lines + views)


def history(lines):
    """이번 근거를 적어 두고, 다른 로그에서 본 지난번 것이 있으면 돌려준다. 나아졌는지 볼 때 쓴다."""
    if not _did or not _did[-1].get("key"):
        return []
    key, code = _did[-1]["key"], _did[-1]["code"]
    old = [x for x in recall(HISTORY).get(key, []) if x["code"] != code]
    text = [re.sub(r"\[([^]]*)\]\([^)]*\)", r"\1", x).replace("*", "")[2:] for x in lines]
    note(HISTORY, **{key: old[-4:] + [{"code": code, "day": _did[-1]["day"], "lines": text}]})
    return [f"지난번({old[-1]['day']}) 같은 분석: " + " / ".join(old[-1]["lines"])] if old else []


def go(text, url):
    """누르면 그 기록이 열리는 글자."""
    return f"[{str(text).replace('[', '(').replace(']', ')')}]({url})" if url else str(text)


def table(*head):
    return "| " + " | ".join(head) + " |\n" + "|---" * len(head) + "|"


_raw = {}      # 표 한 줄 → 화면에 그릴 숫자


def screen(kind, name, data, label=None):
    """자료를 화면 파일 하나로 저장하고 답에 붙일 링크를 알려준다. 화면을 못 만들어도 분석은 그대로 나온다."""
    try:
        with open(os.path.join(ROOT, "tools", "view.html"), encoding="utf-8") as f:
            page = f.read()
        os.makedirs(os.path.join(MY, "view"), exist_ok=True)
        write_page(os.path.join(MY, "view", name + ".html"), page, {"kind": kind, **data})
    except OSError as e:
        print(f"화면은 저장하지 못함: {e}")
        return
    print(f"{VIEW}📊 [{label or '화면으로 보기'}](my/view/{name}.html)")


def squeeze(d):
    """화면 자료를 압축한 글자. 앱이 큰 화면 파일을 못 띄울 수 있어 파일을 작게 만든다."""
    return base64.b64encode(zlib.compress(json.dumps(d, ensure_ascii=False, separators=(",", ":")).encode(), 9)).decode()


def write_page(path, page, d, others=()):
    """화면 파일 하나를 쓴다. others는 함께 담을 다른 리플레이. 전장 지도는 여러 전투가 같은 것을 쓰므로 한 번만 담는다."""
    maps, slim = [], []
    for x in (d, *others):
        field = (x.get("replay") or {}).get("map")
        if field and field.get("src"):
            if field["src"] not in maps:
                maps.append(field["src"])
            x = {**x, "replay": {**x["replay"], "map": {**field, "src": maps.index(field["src"])}}}
        slim.append(x)
    pack = {"maps": maps, "fights": {str(x["no"]): squeeze({k: v for k, v in x.items() if k != "day"}) for x in slim[1:]}}
    text = page.replace("/*PACK*/", json.dumps(pack)).replace("/*DATA*/", squeeze(slim[0]))
    if len(text) > PAGE_KB * 1000 and others:      # 앞의 것이 최근에 만든 것이라 뒤에서부터 뺀다
        return write_page(path, page, d, others[:-1])
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def read_page(path):
    """write_page로 쓴 화면의 자료. 예전 도구가 만든 화면이면 없음."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    data, pack = (re.search(rf'<script id="{k}" type="text/plain">(.*?)</script>', text, re.S) for k in ("data", "pack"))
    if not data or not pack:
        return {}
    d, maps = json.loads(zlib.decompress(base64.b64decode(data[1]))), json.loads(pack[1])["maps"]
    if (d.get("replay") or {}).get("map"):
        d["replay"]["map"]["src"] = maps[d["replay"]["map"]["src"]]
    return d


def nicked(units, cls):
    """이름을 가렸을 때 부르는 말("도적 2")을 리플레이의 사람마다 붙인다. 같은 직업이 여럿이면 이름 순서로 번호를 매겨, 트라이가 바뀌어도 같은 사람은 같은 번호다."""
    kind = {u["name"]: CLASS_KR.get(cls.get(u["name"]), u["job"]) for u in units if not u["me"]}
    for u in units:
        if not u["me"]:
            same = [n for n, k in sorted(kind.items()) if k == kind[u["name"]]]
            u["as"] = kind[u["name"]] + (f" {same.index(u['name']) + 1}" if len(same) > 1 else "")


def bundle(code):
    """이 로그로 만든 리플레이들을 서로의 화면에 담아, 한 화면 안에서 바꿔 볼 수 있게 한다.
    클로드 앱은 화면 파일을 하나씩 따로 띄우므로 옆 파일로 가는 링크는 끊긴다. 최근 것부터 PACKED개까지, 파일이 PAGE_KB를 넘지 않게 담는다."""
    try:
        pages = []
        for path in sorted(glob.glob(os.path.join(MY, "view", f"{code}-*-전투.html")), key=os.path.getmtime, reverse=True)[:PACKED + 1]:
            d = read_page(path)
            if d.get("replay") and d.get("day"):
                nicked(d["replay"]["units"], d.get("cls") or {})      # 예전 도구로 만든 것에는 없다
                pages.append((path, os.stat(path), d))
        with open(os.path.join(ROOT, "tools", "view.html"), encoding="utf-8") as f:
            page = f.read()
        for path, was, d in pages if len(pages) > 1 else ():
            write_page(path, page, d, [x for _, _, x in pages if x["no"] != d["no"]])
            os.utime(path, (was.st_atime, was.st_mtime))      # 오래된 것부터 지우는 순서가 바뀌지 않게 한다
    except (OSError, ValueError, KeyError, TypeError, IndexError, zlib.error):
        pass


def versus(name, me, refs, show, more=False, always=False, url=None, urls=None):
    """표 한 줄. 비교 대상의 범위 안이거나 차이가 작으면 없음. more는 많을수록 나쁜 값, always는 차이가 없어도 보여줄 값.
    항목 이름은 내 기록(url), 보통 값은 거기에 가장 가까운 사람의 기록(urls)으로 열린다."""
    mid = statistics.median(refs)
    raw = {"name": name, "url": url, "me": me, "refs": refs, "show": show(me), "usual": show(mid), "low": show(min(refs)), "high": show(max(refs)), "more": more}
    raw["near"] = urls and urls[min(range(len(refs)), key=lambda n: abs(refs[n] - mid))]
    name, usual = go(name, url), go(show(mid), raw["near"])

    def keep_raw(mark, text):
        _raw[text] = {**raw, "far": {"🟥": 2, "🟨": 1}.get(mark, 0)}
        return text
    if more:
        times = round(me / mid, 1) if mid else None
        if me <= max(refs) or times and times < 1.3:
            return keep_raw("🟩", f"| 🟩 {name} | **{show(me)}** | {usual} | 비슷하거나 적음 |") if always else None
        mark, text = "🟨" if times and times < 2 else "🟥", f"{times:g}배 많음" if times else "보통은 0"
    else:
        pct = round(100 * me / mid) if mid else 100
        same = me >= min(refs) or pct >= 80
        if same and not always:
            return None
        mark, text = "🟩" if same else "🟥" if pct < 40 else "🟨", f"{bar(pct)} {pct}%"
    return keep_raw(mark, f"| {mark} {name} | **{show(me)}** | {usual} | {text} |")


def strip(m, R, pick, title, view):
    """30초를 한 칸으로 칠한 표와 가장 뒤처진 구간. 제목은 전투 전체, 분은 그 시간만 열린다. 비교한 사람이 자주 쓰지 않는 기술이거나 모두 비슷하면 없음."""
    STEP = 30000
    count = lambda r, s, e: sum(pick(i) and s <= t < e for t, i in r["when"])
    usual = statistics.median(count(r, 0, r["ms"]) / r["ms"] * STEP for r in R)
    if usual < 2:
        return None
    cells, short = [], []
    for s in range(0, int(m["ms"]) - STEP // 2, STEP):
        e = min(s + STEP, m["ms"])
        v = [count(r, s, e) for r in R if r["ms"] >= e]
        if len(v) < 3:
            break
        mid, me = statistics.median(v), count(m, s, e)
        short.append(mid - me)
        cells.append("⬜" if mid < usual * (e - s) / STEP / 2 else "🟩" if me >= min(v) or round(100 * me / mid) >= 80 else "🟥" if round(100 * me / mid) < 40 else "🟨")
    if not {"🟥", "🟨"} & set(cells):
        return None
    # 가장 나쁜 색이 이어진 곳 가운데 모자란 횟수가 가장 많은 곳
    bad, runs = "🟥" if "🟥" in cells else "🟨", [[]]
    for n, c in enumerate(cells):
        if c == bad:
            runs[-1].append(n)
        elif runs[-1]:
            runs.append([])
    worst = max(runs, key=lambda r: sum(short[n] for n in r))
    worst = (worst[0] * STEP, min((worst[-1] + 1) * STEP, m["ms"]))
    alone = len(range(0, int(m["ms"]) - STEP // 2, STEP)) - len(cells)      # 비교한 사람의 전투가 먼저 끝나 견줄 수 없는 칸
    cells += ["➖"] * alone
    dead = max(0, round(m["full"] / STEP) - len(cells)) if m.get("full", 0) > m["ms"] else 0      # 죽어서 끝난 트라이는 뒤를 💀로 채운다
    cells += ["💀"] * dead
    per = 2 if len(cells) <= 16 else 4
    rows = ["".join(cells[i:i + per]) for i in range(0, len(cells), per)]
    part = lambda i: window(m["t0"], i * per * STEP, min((i + 1) * per * STEP, m.get("full", m["ms"])))
    return f"**{go(title, m['at'] + view)}** (한 칸 30초)\n\n{table(*(go(f'{i * per // 2}분', m['at'] + view + part(i)) for i in range(len(rows))))}\n| {' | '.join(rows)} |\n\n{KEYS}{' · ➖ 비교한 사람의 전투가 먼저 끝남' if alone else ''}{' · 💀 죽은 뒤' if dead else ''}", worst


def cmd_setup(a):
    os.makedirs(os.path.join(MY, "records"), exist_ok=True)
    if not os.path.exists(KEY):
        with open(KEY, "w", encoding="utf-8") as f:
            f.write(KEY_FORM)
    print("키 파일:", KEY)
    print("키 발급 화면:", CLIENTS, "(브라우저로 열었음)" if sys.platform in ("win32", "darwin") and webbrowser.open(CLIENTS) else "(직접 여세요)")
    try:
        if sys.platform == "win32":
            subprocess.Popen(["notepad.exe", KEY])
        elif sys.platform == "darwin":
            subprocess.Popen(["open", "-e", KEY])
        else:
            return
        print("메모장으로 열었음")
    except OSError:
        print("자동으로 열지 못함. 위 위치의 파일을 직접 여세요")


def bosses(fs):
    """(네임드, 난이도)마다 [전투 수, 잡았나]. 처음 간 순서."""
    out = collections.OrderedDict()
    for f in fs:
        b = out.setdefault((f["name"], f["difficulty"]), [0, False])
        b[0] += 1
        b[1] = b[1] or bool(f["kill"])
    return out


def tried(fs):
    return ", ".join(f"{n} {LEVEL[lv]} {('한 번에' if t == 1 else f'{t}트 만에') + ' 잡음' if k else f'{t}트, 못 잡음'}" for (n, lv), (t, k) in bosses(fs).items())


SETUP = """다음: 아래대로 한 단계씩 안내한다. 이미 물은 질문이 있으면 기억해 두었다가 준비가 끝나는 즉시 답한다
1. 처음 한 번만 하면 되고 키 발급 화면과 메모장이 열린다고 알린 뒤 setup을 실행한다
2. 열린 화면에서 Warcraft Logs에 로그인하고 새 클라이언트(Create Client)를 만들게 한다. 이름은 '로그 분석용'처럼 알아볼 수 있게(알아보기 힘들면 WCL이 키를 취소할 수 있음), Redirect URL은 http://localhost, Public Client는 켜지 않고 Create를 누른다. 화면 그림은 https://github.com/rireya/wow-log-kit#readme 의 4번에 있다
3. 아래 초록색 칸에 나온 Client ID와 Client Secret을 메모장의 = 뒤에 붙여넣고 저장한 뒤 "저장했어"라고 말하게 한다. Secret은 다시 볼 수 없으니 저장할 때까지 창을 닫지 않게 한다
4. 저장했다고 하면 start를 다시 실행한다
키를 채팅에 붙여넣게 하지 않는다. 붙여넣었으면 그 키를 지우고 새로 만들게 한다. 화면이 설명과 다르면 무엇이 보이는지 묻고, 막히면 한 동작씩 나눠 말한다"""


def cmd_start(a):
    """준비 상태와 다음 할 일. 첫 대화와 '어떻게 써?'에 이것 하나만 실행하면 된다."""
    lost = not all(os.path.exists(os.path.join(ROOT, n)) for n in OURS)      # 새 파일이 생긴 버전으로 막 바뀌었으면 그 파일은 새 도구가 이어서 받는다
    if (lost or not a.renewed) and not os.path.exists(NO_UPDATE):
        try:
            got, new = renew()
        except (Stop, OSError):      # 새 버전을 못 받아도 지금 것으로 계속한다
            got = None
        if got:
            tell(got, new)
            sys.stdout.flush()
            if "tools/wow.py" in got and not a.renewed:      # 새 도구로 이어서 실행한다
                sys.exit(subprocess.run([sys.executable, os.path.abspath(__file__), "start", "--renewed"]).returncode)
    try:
        with open(KEY, encoding="utf-8-sig", errors="replace") as f:
            filled = len(re.findall(r"(?m)^[^#=\n]*=[ \t]*\S+", f.read())) >= 2
    except OSError:
        filled = False
    if not filled:
        print("상태: 준비 1/2 · Warcraft Logs 키가 아직 없음\n" + SETUP)
        return
    try:
        wcl("{%s}" % LIMITS, meter=False)
    except Spent:
        print("상태: 지금은 한도를 다 써서 받아 둔 로그만 볼 수 있음. 설정은 건드리지 않는다")
    except BadKey as e:
        print(f"상태: 준비 1/2 · 키가 있지만 로그인하지 못함({e})\n다음: 메모장에 두 값이 바뀌거나 잘리지 않았는지 확인하게 한다. setup을 실행하면 다시 열린다")
        return
    except Stop as e:
        print(f"상태: Warcraft Logs에 접속하지 못함({e})\n다음: 키 문제가 아니므로 설정은 건드리지 않는다. 인터넷에 연결됐는지, 브라우저에서 warcraftlogs.com이 열리는지 묻고 잠시 뒤 다시 한다")
        return
    cs = saved()
    if not cs:
        print("상태: 준비 2/2 · 키는 됨. 캐릭터 등록만 남음\n다음: \"레이드에 가는 캐릭터를 모두 알려주세요. 이름과 서버만 있으면 되고, 하나여도 돼요\"라고 묻고, me <캐릭터> <서버> <캐릭터> <서버>처럼 이어서 한 번에 등록한다. 등록하지 못한 것만 다시 묻는다")
        return
    with ThreadPoolExecutor(3) as t:
        each = list(t.map(lambda c: logs_of(c, 12, "code startTime endTime zone{id}"), cs))
        raid_in = lambda r, c: [f for f, _ in joined(r["code"], c["name"]) if f["difficulty"] in (3, 4, 5)]
        latest = list(t.map(lambda c, rs: next((r for r in rs if raid_in(r, c)), None), cs, each))

        def before(c, rs, new):
            """마지막 레이드 앞 일주일의 다른 레이드. 같은 공격대 로그만 보고, 시간이 겹치는 로그는 받지 않는다."""
            out, night = [], [new]
            for _ in rs:      # 여럿이 나눠 올린 그날 밤의 로그를 모두 마지막 레이드로 본다
                night += [r for r in rs if r not in night and any(r["startTime"] < x["endTime"] and x["startTime"] < r["endTime"] for x in night)] if new else []
            for r in rs if new else []:
                if (r["startTime"] < new["startTime"] and new["startTime"] - r["startTime"] < WEEK * 1000 and r["zone"] == new["zone"]
                        and not any(r["startTime"] < x["endTime"] and x["startTime"] < r["endTime"] for x in night + out) and raid_in(r, c)):
                    out.append(r)
            return out
        prior = list(t.map(before, cs, each, latest))
    print("상태: 준비 끝 · 캐릭터 " + (called(cs[0]) if len(cs) == 1 else f"{len(cs)}개"))
    say = lambda c, r: f"{day(r['startTime'])[:10]} {tried(raid_in(r, c))} · {link(r['code'], 'last')}"
    if len(cs) > 1:
        for c, r, old in zip(cs, latest, prior):
            print(f"  {called(c)} · " + (f"마지막 레이드 {say(c, r)}" if r else "최근 로그에 레이드 없음"))
            for x in old:
                print(f"    그 앞 일주일: {say(c, x)}")
    if len(cs) > 1:
        newest = max((r["startTime"] for r in latest if r), default=0)
        near = [c["name"] for c, r in zip(cs, latest) if r and newest - r["startTime"] < 14 * 86400e3]
        if len(near) > 1:
            print(f"  비슷한 때 레이드한 캐릭터가 {len(near)}개({', '.join(near)}). 질문에 나온 이름, 직업, 날짜, 네임드, 난이도에 맞는 캐릭터가 위에서 하나뿐이면 그 캐릭터로 보고, 둘 이상이면 분석하기 전에 그 캐릭터들만 놓고 묻는다")
            print("  묻는 법: 표와 물음 한 줄로 끝낸다. \"내 탱커\"처럼 역할로 말하면 그 역할이 되는 직업만 남긴다. \"부캐\", \"본캐\"는 정해진 것이 없으니 묻는다. 로그를 뒤져 짐작하지 않는다. 대답을 들으면 처음 질문을 되묻지 말고 바로 분석하고, \"아무거나\"면 전투가 가장 많은 캐릭터로 한다. 이번 주를 물었으면 week가 고를 표를 준다")
            print("  직업이 다른 캐릭터끼리 피해나 점수를 견주지 않는다. 캐릭터 추가는 me, 빼기는 forget <이름>")
        elif near:
            print(f"  최근에 레이드한 캐릭터는 {near[0]}뿐. 질문에 캐릭터가 없으면 묻지 않고 {near[0]}로 본다")
    if not any(latest):
        first = max((r for rs in each for r in rs), key=lambda r: r["startTime"], default=None)
        print("최근 공개 로그에 레이드가 없음" + (f"(가장 최근 로그 {day(first['startTime'])})" if first else "") + "\n물어볼 만한 것: 로그 주소를 붙여넣고 \"나 왜 죽었어?\"")
        return
    i = max(range(len(cs)), key=lambda i: latest[i]["startTime"] if latest[i] else 0)
    who, new = cs[i], latest[i]
    # 공대원 여럿이 같은 레이드를 올렸으면 전투가 가장 많은 것을 쓴다
    last = max((r for r in each[i] if r["startTime"] < new["endTime"] and new["startTime"] < r["endTime"]), key=lambda r: len(raid_in(r, who)))
    boss = bosses(raid_in(last, who))
    date = "%d월 %d일" % time.localtime(last["startTime"] / 1000)[1:3]
    print(f"가장 최근 레이드: {who['name'] + ' · ' if len(cs) > 1 else ''}{day(last['startTime'])} · {link(last['code'], 'last')}")
    print("  " + tried(raid_in(last, who)))
    for (n, lv), (_, k) in boss.items():
        fs = [f for f in raid_in(last, who) if (f["name"], f["difficulty"]) == (n, lv)]
        if not k and len(fs) > 1:
            far = min(fs, key=lambda f: f["fightPercentage"] or 100)
            print(f"  {n} {LEVEL[lv]}에서 가장 멀리 간 트라이는 {fs.index(far) + 1}트({far['fightPercentage'] or 0:.0f}% 남음), 마지막은 {len(fs)}트")
        elif k:
            print(f"  {n} {LEVEL[lv]}, 잡은 트라이는 {', '.join(f'{i}트' for i, f in enumerate(fs, 1) if f['kill'])}")
    try:
        with open(os.path.join(MY, "records", "메모.md"), encoding="utf-8") as f:
            memo = f.read().strip()
        if memo:
            print("기억해 달라고 한 것:\n" + memo[-1500:])
    except OSError:
        pass
    if len(cs) == 1:
        for x in prior[0]:
            print(f"그 앞 일주일: {say(who, x)}")
    stuck = max((b for b in boss if not boss[b][1]), key=lambda b: boss[b][0], default=None)
    kill = next((b for b in reversed(boss) if boss[b][1]), None)
    ask = [f"{date} 레이드 리플레이 보여줘", "내 캐릭 이번 주 로그 분석해줘"]
    ask[2:2] = [f"{c['name']} 이번 주 로그 분석해줘" for c, r in zip(cs, latest) if c is not who and r and time.time() - r["startTime"] / 1000 < WEEK][:1]
    if stuck:
        ask += [f"{stuck[0]}에서 나 왜 자꾸 죽어?", f"우리 공대 {stuck[0]} 어디서 막히는 거야?", f"{stuck[0]} 아직 못 본 뒷부분 공부하자. 공생기는 어떻게 돌려?"]
    if kill:
        ask.append(f"{kill[0]} 킬에서 내 딜(힐) 어땠어? 뭘 고쳐야 해?")
    try:
        if any(n.endswith(".md") for n in os.listdir(os.path.join(MY, "records"))):
            ask.append("지난번 분석보다 나아졌어?")
    except OSError:
        pass
    m = recall(METER)
    if m.get("stuck") and not _spent and time.time() - m.get("stuck_at", 0) < 86400:
        print(f"한도 때문에 멈춘 분석이 있음: {m['stuck']}\n  새 질문이 없거나 \"이어서 해줘\"라고 하면 이것부터 실행한다")
    print("물어볼 만한 것:\n" + "\n".join("- " + q for q in ask))


# ---------- 새 버전 ----------

VERSION, NO_UPDATE = os.path.join(ROOT, "tools", "version.json"), os.path.join(MY, "no-update")
OURS = ("CLAUDE.md", "시작하기.txt", "tools/wow.py", "tools/view.html", "tools/help.md", ".claude/agents/deep.md")      # 새로 받는 파일. 허용 규칙(.claude/settings.json)과 키, 기록(my)은 건드리지 않는다


def renew():
    """새 버전이 있으면 지침과 도구를 바꾼다. 모두 받아서 확인한 뒤에만 쓰고, 전 것은 my/old에 남긴다. 바뀐 파일과 버전 정보를 준다."""
    def fetch(path):
        code, text = post(KIT + urllib.parse.quote(path), None, {"Cache-Control": "no-cache"})
        if code != 200:
            raise Stop(f"새 버전을 받지 못함(HTTP {code})")
        return text.encode("utf-8")
    try:
        new = json.loads(fetch("version.json"))
        want = {n: new["files"][n] for n in OURS}
    except (ValueError, KeyError, TypeError):
        raise Stop("새 버전 정보를 읽지 못함")
    mark = lambda b: hashlib.sha256(b).hexdigest()
    got = {}
    for n, h in want.items():
        try:
            with open(os.path.join(ROOT, n), "rb") as f:
                same = mark(f.read()) == h
        except OSError:
            same = False
        if not same:
            got[n] = fetch("wow-log/" + n)
            if mark(got[n]) != h:      # 올리는 중이거나 중간에 바뀐 파일
                raise Stop("새 버전이 아직 다 올라오지 않음. 잠시 뒤에 다시 받을 것")
    if "tools/wow.py" in got:
        try:
            compile(got["tools/wow.py"], "wow.py", "exec")
        except (SyntaxError, ValueError):
            raise Stop("새 버전의 도구가 잘못되어 받지 않음")
    if got:
        old = os.path.join(MY, "old")
        os.makedirs(old, exist_ok=True)
        for n, data in got.items():
            path = os.path.join(ROOT, n)
            if os.path.exists(path):
                shutil.copyfile(path, os.path.join(old, os.path.basename(n)))
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path + ".new", "wb") as f:
                f.write(data)
            os.replace(path + ".new", path)
    with open(VERSION, "w", encoding="utf-8") as f:
        json.dump(new, f, ensure_ascii=False)
    return got, new


def version():
    return recall(VERSION).get("version", "?")


def tell(got, new):
    print(f"새 버전을 받음({new['version']}): {new.get('news', '')}")
    if "CLAUDE.md" in got:
        print("다음: 지침이 바뀌었으니 CLAUDE.md를 지금 다시 읽고 그대로 따른다. 답 끝에 \"분석 방법이 새 버전으로 바뀌었어요\"라고 바뀐 점과 함께 한 줄로 알린다")
    if ".claude/agents/deep.md" in got:
        print("깊은 분석(deep)은 새 대화부터 새 것으로 된다. 이 대화에서 맡길 수 없으면 새 대화를 열어 물어보게 한다")


def cmd_update(a):
    if a.off or a.on:
        os.makedirs(MY, exist_ok=True)
        if a.off:
            open(NO_UPDATE, "w").close()
        elif os.path.exists(NO_UPDATE):
            os.remove(NO_UPDATE)
        print("자동 업데이트를 " + ("껐음. \"업데이트해줘\"라고 하면 그때 받는다" if a.off else "켰음"))
        return
    got, new = renew()
    if got:
        tell(got, new)
    else:
        print(f"이미 최신 버전임({new['version']}): {new.get('news', '')}")


# ---------- 한도 ----------

_did = []


def did(what, code=None, ms=None, who=None, key=None):
    """끝낸 분석을 적어 둔다. 한도가 막히면 이 목록에서 지금 볼 수 있는 것을 고른다."""
    _did.append({"what": what, "code": code, "day": "%d월 %d일" % time.gmtime(ms / 1000 + 9 * 3600)[1:3] if ms else None, "who": who, "key": key})


def finish(a):
    """명령이 끝나면 한도를 적어 두고, 답에 붙일 한도 한 줄을 준다."""
    cmd = " ".join(x for x in sys.argv[1:] if x != "--more")
    if _meter:
        note(METER, **_meter)
    if _did:
        note(DONE, **{cmd: {**_did[-1], "at": time.time()}})
    if recall(METER).get("stuck") == cmd and not _spent:
        note(METER, stuck=None)
    if a.cmd in ("setup", "me", "forget", "wait", "query", "update", "open"):
        return
    if _late:
        print(f"\n주의: 한도가 막혀 {day(min(_late) * 1000)}까지 받아 둔 로그로 답함. 그 뒤에 올라온 전투는 빠져 있다고 한 줄로 밝힐 것")
    if _spent:
        blocked(a)
    elif battery():
        print("\n== 한도 (로그를 분석한 답의 맨 마지막 줄에 그대로 붙일 것. 명령을 여럿 실행했으면 마지막에 나온 것 하나만)\n" + battery())


def blocked(a):
    """한도가 막혔을 때 늘 같은 안내. 언제 풀리는지와, 그동안 볼 수 있는 것을 준다."""
    cmd = " ".join(x for x in sys.argv[1:] if x != "--more")
    if _meter:
        note(METER, **_meter)
    if a.cmd in ("week", "fights", "death", "compare", "mechanic", "study") and not _did:
        note(METER, stuck=cmd, stuck_at=time.time())
    until = left()[2]
    when, mins = at_time(until), max(1, int((until - time.time()) / 60) + 1)
    head = "다른 사람과 비교하는 조회 한도를 다 썼어요" if _spent.ranks else "로그 조회 한도를 다 썼어요"
    old = sorted(((k, v) for k, v in recall(DONE).items() if time.time() - v["at"] < 14 * 86400 and k != cmd), key=lambda x: -x[1]["at"])[:5]
    if a.cmd == "start":
        print("다음: 질문이 있었으면 그 질문에 맞는 명령을 한 번 실행한다. 받아 둔 로그면 지금도 답이 나오고, 아니면 멈춘 분석으로 적혀 나중에 이어서 할 수 있다. 어느 로그인지 몰라 실행할 수 없거나 질문이 없었으면 아래 안내로 답한다")
    print("\n== 한도가 막혔을 때의 안내 (이 분석은 여기서 멈춘다. 다시 실행하지 말고, 아래를 글자 그대로 옮긴 뒤 답을 끝낼 것)\n")
    print(f"⏳ **{head}. " + f"{when}에 저절로 풀려요.** (약 {mins}분 뒤)")
    print("\n고장이 아니에요. Warcraft Logs가 한 시간에 새로 받을 수 있는 양을 정해 두었어요." + (" 그날 전투 보기와 사망 분석은 지금도 새로 할 수 있어요." if _spent.ranks else ""))
    ask = "기다렸다가 하던 분석을 이어서 할까요?" if recall(METER).get("stuck") else "풀린 뒤에 볼까요?"
    if old:
        print("기다리는 동안 이미 받아 둔 로그는 볼 수 있어요.\n\n" + table("지금 볼 수 있는 것", "로그"))
        for _, v in old:
            print(f"| {v['what']} | " + (go(f"{v['day']} {v['who'] or ''}".strip(), link(v["code"], "last").split("?")[0]) if v["code"] else "한 주 전체" if k.startswith("week") else "잡은 공대의 로그") + " |")
        print("\n이 중에서 먼저 볼까요? 아니면 " + ask)
        print("\n== 표의 것을 고르면 실행할 명령 (사용자에게 보여주지 않는다. 한도가 들지 않는다)")
        for k, v in old:
            print(f"- {v['what']}: {k}")
    else:
        print("\n" + ask)
    print("\n== 기다리겠다고 하면\nwait를 백그라운드로 실행하고, 풀리면 이어서 하겠다고 한 줄로 말한다. 앱을 켜 두어야 한다고 함께 알린다. 백그라운드로 실행할 수 없으면 그 시각에 \"이어서 해줘\"라고 말해 달라고 한다")


def cmd_wait(a):
    """한도가 다시 찰 때까지 기다린다."""
    global _spent
    stop = time.time() + 65 * 60
    until = recall(METER).get("until", 0)
    while time.time() < stop:
        time.sleep(max(0, min(until + 20, stop) - time.time()))
        _spent = None
        _meter.clear()
        try:
            wcl("{%s}" % LIMITS, meter=False)
            break
        except Spent:
            until = time.time() + 280
    else:
        raise Stop("아직 풀리지 않음. check로 다시 확인할 것")
    m = recall(METER)
    print("한도가 다시 찼음" + (f"\n멈춘 분석: {m['stuck']}\n다음: 이 명령을 바로 실행해 처음 질문에 답한다" if m.get("stuck") else "\n다음: 사용자가 처음 물은 것을 이어서 분석한다"))


def cmd_check(a):
    r = wcl("{%s}" % LIMITS, meter=False)["rateLimitData"]
    print("로그인 됨")
    print(f"이번 시간 사용 {r['pointsSpentThisHour']:.0f}/{r['limitPerHour']} · 순위 조회 {r['databasePointsSpentThisHour']:.0f}/{r['databaseLimitPerHour']} · {r['pointsResetIn'] // 60}분 뒤 초기화\n이 계정의 한도이고 WCL 구독 등급에 따라 다름. 등급을 바꾸면 도구가 알아서 맞추므로 고칠 것이 없음")


def cmd_me(a):
    region = a.region.lower()
    if len(a.pairs) % 2:
        raise Stop("캐릭터와 서버를 짝지어 적으세요. 예: me 캐릭터하나 아즈샤라 캐릭터둘 하이잘")
    ids = {"us": 1, "eu": 2, "kr": 3, "tw": 4, "cn": 5}
    if region not in ids:
        raise Stop("지역은 kr, us, eu, tw, cn 중 하나")
    rows, page = [], 1
    while True:
        s = wcl("query($i:Int,$p:Int){worldData{region(id:$i){servers(limit:100,page:$p){has_more_pages data{name slug}}}}}",
                {"i": ids[region], "p": page})["worldData"]["region"]["servers"]
        rows += s["data"]
        if not s["has_more_pages"]:
            break
        page += 1
    chars, done, odd = saved(), [], []
    fresh = lambda c: bool(c and c["recentReports"]["data"]) and time.time() - c["recentReports"]["data"][0]["startTime"] / 1000 <= 60 * 86400

    def look(slug, *names):
        """그 서버의 캐릭터들. 공개 로그가 없는 이름은 없음(None)."""
        got = wcl("query($s:String,$r:String,%s){characterData{%s}}" % (",".join(f"$n{i}:String" for i in range(len(names))),
                  " ".join("c%d:character(name:$n%d,serverSlug:$s,serverRegion:$r){name classID server{name} recentReports(limit:1){data{startTime}}}" % (i, i) for i in range(len(names)))),
                  {"s": slug, "r": region, **{f"n{i}": n for i, n in enumerate(names)}})["characterData"]
        return [got[f"c{i}"] for i in range(len(names))]
    for name, server in zip(a.pairs[::2], a.pairs[1::2]):
        want = server.replace(" ", "").lower()
        slug = next((x["slug"] for x in rows if want in (x["name"].replace(" ", "").lower(), x["slug"].lower())), None)
        if not slug:
            print(f"등록 못 함: {server} 서버를 찾지 못함. 가능한 서버: " + ", ".join(x["name"] for x in rows[:40]))
            continue
        c = look(slug, name)[0]
        if not fresh(c) and "가" <= name[-1] <= "힣":      # "가나야 아즈샤라야"를 "가나"로 알아듣는 것처럼, 말끝을 이름과 헷갈렸을 수 있다
            near = [x for x in look(slug, name + "야", name + "이", *([name[:-1]] if name[-1] in "야이" and len(name) > 2 else [])) if fresh(x)]
            if len(near) == 1:
                print(f"'{name}'은(는) 두 달 안의 공개 로그가 없고 '{near[0]['name']}'은(는) 있어 그쪽으로 등록함. 답에서 \"{near[0]['name']}({CLASSES.get(near[0]['classID'])})로 등록했어요\"라고 밝히고, 아니라고 하면 forget {near[0]['name']}으로 뺀 뒤 맞는 이름으로 me를 실행한다")
                c = near[0]
        if not c:
            print(f"등록 못 함: {name}-{server} 캐릭터의 공개 로그가 Warcraft Logs에 없음")
            continue
        new = {"name": c["name"], "server": slug, "server_name": c["server"]["name"], "region": region, "class": CLASSES.get(c["classID"])}
        chars = [x for x in chars if (x["name"], x.get("server")) != (new["name"], slug)] + [new]
        done.append(new)
        last = c["recentReports"]["data"]
        print(f"등록함: {called(new)}", f"· 가장 최근 로그 {day(last[0]['startTime'])}" if last else "· 공개 로그 없음")
        if not fresh(c):      # 이름을 틀리면 같은 서버의 다른 사람이 등록된다
            odd.append(f"{new['name']}({new['class'] or '직업 모름'}, " + (f"마지막 로그 {day(last[0]['startTime'])[:10]})" if last else "공개 로그 없음)"))
    if not done:
        raise Stop("등록한 캐릭터가 없음")
    keep_chars(chars)
    if odd:
        print(f"확인할 것: 두 달 안에 올라온 로그가 없어 이름을 잘못 적었을 수 있음. 답의 첫 줄에서 \"{', '.join(odd)}, 이 캐릭터가 맞나요?\"라고 묻는다. 아니라고 하면 맞는 이름으로 me를 실행하고, 잘못 넣은 이름은 forget <이름>으로 뺀다")
    a.renewed = True      # 새 버전은 방금 start가 확인했다
    cmd_start(a)


def keep_chars(chars):
    os.makedirs(MY, exist_ok=True)
    with open(CHAR, "w", encoding="utf-8") as f:
        json.dump(chars, f, ensure_ascii=False, indent=1)


def cmd_forget(a):
    name = a.name.split("-")[0].lower()
    chars = saved()
    left = [c for c in chars if c["name"].lower() != name]
    if len(left) == len(chars):
        raise Stop(f"{a.name}은(는) 등록되어 있지 않음. 등록한 캐릭터: " + (", ".join(map(called, chars)) or "없음"))
    keep_chars(left)
    print("등록에서 뺌. 남은 캐릭터: " + (", ".join(map(called, left)) or "없음"))


def cmd_open(a):
    """앱에서 화면이 안 열릴 때, 저장해 둔 화면을 평소 쓰는 브라우저로 연다. 화면 폴더 안의 파일만 연다."""
    pages = sorted(glob.glob(os.path.join(MY, "view", "*.html")), key=os.path.getmtime, reverse=True)
    want = os.path.basename((a.page or "").replace("\\", "/"))
    path = next((x for x in pages if want in os.path.basename(x)), None)
    if not path:
        raise Stop("열 화면이 없음. 먼저 전투나 이번 주를 분석한다" if not pages else f"{want} 화면이 없음. 있는 것(최근 순): " + ", ".join(os.path.basename(x) for x in pages[:8]))
    try:
        if sys.platform == "win32":
            os.startfile(path)
        elif not webbrowser.open(pathlib.Path(path).resolve().as_uri()):
            raise OSError("브라우저를 찾지 못함")
    except OSError as e:
        raise Stop(f"브라우저를 열지 못함({e}). {path} 파일을 더블클릭하라고 안내한다")
    print(f"브라우저로 열었음: {os.path.basename(path)}. 창이 안 보이면 작업 표시줄의 브라우저를 눌러 보라고 안내한다")


def cmd_recent(a):
    cs, seen = characters(a.char), {}
    for c in cs:
        for r in logs_of(c, min(a.n, 100), "code title startTime endTime zone{name}"):
            seen.setdefault(r["code"], (r, []))[1].append(c["name"])
    rows = sorted(seen.values(), key=lambda x: -x[0]["startTime"])[:a.n]
    if not rows:
        raise Stop("최근 공개 로그가 없음")
    prev = None
    for r, who in rows:
        # 공대원 여럿이 같은 레이드를 올리면 시각이 겹친다
        same = prev and r["startTime"] < prev["endTime"] and prev["startTime"] < r["endTime"]
        print(f"{day(r['startTime'])}~{day(r['endTime'])[-5:]} | {(r['zone'] or {}).get('name', '?')} | {r['title']} | {r['code']}{' | ' + ', '.join(who) if len(cs) > 1 else ''}{'  (위와 같은 시간대, 같은 레이드일 수 있음)' if same else ''}")
        prev = r


def whole(code, mynames):
    """로그 하나의 모든 네임드 전투와 사망."""
    r = report(code, """title startTime masterData{actors(type:"Player"){id name subType} foes:actors(type:"NPC"){id name} abilities{gameID name}}
      fights(killType:Encounters){id encounterID name difficulty kill fightPercentage startTime endTime friendlyPlayers}""")
    fs = raid_fights(r["fights"])
    if not fs:
        raise Stop("이 로그에는 네임드 전투가 없음")
    names = {**{x["gameID"]: x["name"] for x in r["masterData"]["abilities"]}, 1: "평타"}
    cls = {x["id"]: x["subType"] for x in r["masterData"]["actors"]}
    me = {x["id"]: x["name"] for x in r["masterData"]["actors"] if x["name"] in mynames}
    foes = {x["id"]: x["name"] for x in r["masterData"]["foes"]}
    dead, start = collections.defaultdict(list), fs[0]["startTime"]
    while start is not None:
        e = report(code, "events(fightIDs:$f,dataType:Deaths,startTime:$s,endTime:$e,limit:10000){data nextPageTimestamp}",
                   f=[f["id"] for f in fs], s=start, e=fs[-1]["endTime"])["events"]
        for x in e["data"]:
            if x.get("targetID") in cls and x["type"] == "death":
                dead[x["fight"]].append({**x, "skill": slain(x, names, foes)})
        start = e["nextPageTimestamp"]
    for k in dead:
        dead[k].sort(key=lambda x: x["timestamp"])
    return r, fs, names, cls, me, dead


def focus(pulls):
    """공대장이 먼저 볼 것. 첫 사망이 가장 많이 몰린 때와, 그때를 넘긴 트라이가 더 갔는지, 뒤로 갈수록 나아졌는지."""
    first = [p for p in pulls if p["deaths"]]
    longest = max(p["len"] for p in pulls)
    step = next((x for x in (10, 15, 20, 30, 60) if longest / x <= 26), 60)
    span = step * math.ceil(30 / step)
    inside = lambda a: [p for p in first if a <= p["deaths"][0][0] < a + span]
    at = max(range(0, int(longest) + 1, step), key=lambda a: len(inside(a)))
    out = {"step": step, "from": at, "to": at + span, "n": len(inside(at)), "skills": collections.Counter(p["deaths"][0][1] for p in inside(at)).most_common(3)}
    before = [p for p in first if p["deaths"][0][0] < at]
    out["before"] = [len(before), collections.Counter(p["deaths"][0][1] for p in before).most_common(3)]
    left = lambda ps: round(statistics.median(p["left"] for p in ps))
    over = [p for p in pulls if p["len"] >= at + span and not (p["deaths"] and p["deaths"][0][0] < at + span)]
    under = [p for p in pulls if p not in over]
    if out["n"] > 1 and len(over) >= 3 and len(under) >= 3:
        out["over"], out["under"] = [len(over), left(over)], [len(under), left(under)]
    if len(pulls) >= 8:
        half = len(pulls) // 2
        out["half"] = [half, left(pulls[:half]), left(pulls[-half:])]
    return out


def evening(code, cs):
    """그날 전체를 화면에 넣을 자료. 전투 화면의 전투 목록에서 다른 트라이를 고를 때 쓴다."""
    r, fs, names, cls, me, dead = whole(code, cs)
    bosses = collections.OrderedDict()
    for f in fs:
        k = f["name"], f["difficulty"]
        b = bosses.setdefault(k, {"name": f"{k[0]} {LEVEL.get(k[1], k[1])}", "all": f"{link(code, 'last').split('?')[0]}?boss={f['encounterID']}&difficulty={k[1]}", "pulls": []})
        b["pulls"].append({"no": f["id"], "n": len(b["pulls"]) + 1, "clock": day(f["startTime"] + r["startTime"])[11:], "s": f["startTime"], "people": len(f["friendlyPlayers"] or []), "len": round((f["endTime"] - f["startTime"]) / 1000, 1), "kill": bool(f["kill"]), "left": 0 if f["kill"] else round(f["fightPercentage"] or 0),
                           "deaths": [[(x["timestamp"] - f["startTime"]) // 100 / 10, x["skill"], x["targetID"] in me, x.get("killingAbilityGameID"), x["targetID"]] for x in dead[f["id"]] if x["timestamp"] - f["startTime"] >= 1000]})
    for b in bosses.values():
        b["focus"] = focus(b["pulls"])
    here = [n for i, n in me.items() if any(i in (f["friendlyPlayers"] or []) for f in fs)]
    return {"date": day(r["startTime"]), "code": code, "level": LEVEL.get(fs[0]["difficulty"], "") if len({k[1] for k in bosses}) == 1 else "", "me": here[0] if len(here) == 1 else None, "source": min(me) if me else None, "log": link(code, 1).split("?")[0],
            "best": furthest(with_me(fs, r["masterData"]["actors"]))["id"], "bosses": list(bosses.values()),
            "names": {x["id"]: x["name"] for x in r["masterData"]["actors"]}, "cls": {x["name"]: cls.get(x["id"]) for x in r["masterData"]["actors"]}}


def cmd_fights(a):
    code, cs = code_of(a.code), [c["name"] for c in characters(a.char)]
    r, fs, names, cls, me, dead = whole(code, cs)
    by = lambda x: f"{x['skill']}({x.get('killingAbilityGameID', '-')})"
    print(f"{r['title']} · {day(r['startTime'])} · 전투 {len(fs)}번")
    came = collections.OrderedDict((n, [f["id"] for f in fs if i in (f["friendlyPlayers"] or [])]) for i, n in me.items())
    if len(cs) > 1:
        print("이 로그의 내 캐릭터: " + (", ".join(f"{n} {len(x)}번({x[0]}~{x[-1]}번 전투)" for n, x in came.items() if x) or "없음"))
    me = set(me)
    _mine.update(n for n, x in came.items() if x)
    print("번호 | 네임드와 트라이 | 길이 | 결과 | 첫 사망(시각, 직업, 기술) | 내 사망")
    total = collections.defaultdict(lambda: {"n": 0, "kill": 0, "best": 100, "len": [], "first": collections.Counter(), "mine": collections.Counter(), "early": 0, "in": 0, "cells": [], "id": 0})
    for f in fs:
        ds = dead[f["id"]]
        my = [x for x in ds if x["targetID"] in me]
        here = bool(me & set(f["friendlyPlayers"] or []))
        t = total[(f["name"], f["difficulty"])]
        t["n"] += 1
        t["in"] += here
        t["kill"] += bool(f["kill"])
        t["best"] = min(t["best"], 0 if f["kill"] else f["fightPercentage"] or 100)
        t["len"].append(f["endTime"] - f["startTime"])
        if ds:
            t["first"][by(ds[0])] += 1
        if my:
            t["mine"][by(my[0])] += 1
            t["early"] += my[0] in ds[:3]
        t["id"] = f["encounterID"]
        before = ds.index(my[0]) if my else None
        if here:
            t["cells"].append("🟩" if before is None else "🟥" if before < 3 else "🟨" if before < len(f["friendlyPlayers"]) / 2 else "⬜")
        first = f"{clock(ds[0]['timestamp'] - f['startTime'])} {cls[ds[0]['targetID']]} {by(ds[0])}" if ds else "-"
        own = " / ".join(f"{clock(x['timestamp'] - f['startTime'])} {by(x)} {ds.index(x) + 1}번째" for x in my) or ("-" if here else "참가 안 함")
        print(f"{f['id']} | {f['name']} {LEVEL.get(f['difficulty'], f['difficulty'])} {t['n']}트 | {clock(f['endTime'] - f['startTime'])} | {'킬' if f['kill'] else '%.0f%% 남음' % (f['fightPercentage'] or 0)} | {first} | {own}")
    print("== 네임드별")
    top = lambda c: ", ".join(f"{k} {n}번" for k, n in c.most_common(4)) or "없음"
    for (boss, diff), t in total.items():
        print(f"{boss} {LEVEL.get(diff, diff)}: {t['n']}번 중 킬 {t['kill']}번, 가장 많이 깎은 때 {t['best']:.0f}% 남음, 전투 길이 중앙값 {clock(statistics.median(t['len']))}")
        print(f"  첫 사망 기술: {top(t['first'])}")
        print(f"  내 사망 기술: {top(t['mine'])} · 먼저 죽은 3명에 든 것 {t['early']}번 / 참가 {t['in']}번")
    many = {k: t for k, t in total.items() if k[1] in (3, 4, 5) and t["n"] >= 5}
    if many:
        print(COPY)
    for (boss, diff), t in many.items():
        view = f"{link(code, 'last').split('?')[0]}?boss={t['id']}&difficulty={diff}&type=deaths"
        if len(t["cells"]) >= 5:
            print(f"\n**{go(f'{boss} {LEVEL[diff]}, 내가 몇 번째로 죽었나', f'{view}&source={min(me)}')}** (한 칸이 전투 하나, 순서대로)\n\n"
                  + " ".join("".join(t["cells"][i:i + 5]) for i in range(0, len(t["cells"]), 5))
                  + "\n\n🟥 먼저 죽은 3명 안 · 🟨 절반이 죽기 전 · ⬜ 공대 절반이 죽은 뒤 · 🟩 안 죽음")
        n = sum(t["first"].values())
        print(f"\n**{go(f'{boss} {LEVEL[diff]}, 첫 사망을 만든 기술', view)}** (누군가 죽은 전투 {n}번)\n\n{table('기술', '횟수', '비중')}")
        for k, c in t["first"].most_common(4):
            skill, i = k[:-1].rsplit("(", 1)
            print(f"| {go(skill, i.isdigit() and view.replace('type=deaths', f'type=damage-taken&ability={i}'))} | {c}번 | {bar(100 * c / n)} {100 * c / n:.0f}% |")
    nights = evening(code, cs)["bosses"]
    for b in nights:
        z = b["focus"]
        if len(b["pulls"]) >= 5:
            print(f"\n공대장이 먼저 볼 것 · {b['name']}: " + (f"첫 사망이 {clock(z['from'] * 1000)}~{clock(z['to'] * 1000)}에 {z['n']}번 몰림({', '.join(f'{k} {c}번' for k, c in z['skills'])})" if z["n"] > 1 else "첫 사망이 몰린 때가 없음")
                  + (f" · 그때까지 아무도 안 죽은 트라이 {z['over'][0]}번은 중앙값 {z['over'][1]}% 남음, 그 전에 죽은 트라이 {z['under'][0]}번은 {z['under'][1]}% 남음" if "over" in z else "")
                  + (f" · 처음 {z['half'][0]}번 중앙값 {z['half'][1]}% → 마지막 {z['half'][0]}번 {z['half'][2]}% 남음" if "half" in z else ""))
    of = {n: i for i, n in names.items()}
    for x in fs:      # 이름이 같은 기술이 여럿이면 실제로 첫 사망을 만든 번호로 잇는다
        if dead[x["id"]]:
            of[dead[x["id"]][0]["skill"]] = dead[x["id"]][0].get("killingAbilityGameID")
    print(fact(f"{day(r['startTime'])} · 네임드 전투 {len(fs)}번"))
    big = sorted((b for b in nights if len(b["pulls"]) >= 5), key=lambda b: (all(x["kill"] for x in b["pulls"][-1:]), -len(b["pulls"])))[:2]
    for b, ((boss, diff), t) in zip(nights, total.items()):
        ps, z = b["pulls"], b["focus"]
        print(fact(f"{b['name']}: {len(ps)}트, " + (f"킬 {t['kill']}번" if t["kill"] else f"가장 멀리 {t['best']:.0f}% 남음(WCL 진행도)") + f" · 내 사망 기술 {top(t['mine'])} · 내가 먼저 죽은 3명에 든 것 {t['early']}트/{t['in']}트"))
        mine_ = lambda x: next(((d[0], n) for n, d in enumerate(x["deaths"], 1) if d[2]), None)
        print(fact("  트라이(길이 결과 | 첫 사망 | 내 사망과 순서): " + " · ".join(f"{x['n']}트 {clock(x['len'] * 1000)} {'킬' if x['kill'] else str(x['left']) + '%'}" + (f"|{clock(x['deaths'][0][0] * 1000)} {x['deaths'][0][1]}" if x["deaths"] else "|-")
                   + (f"|{clock(mine_(x)[0] * 1000)} {mine_(x)[1]}번째" if mine_(x) else "|-") for x in ps)) if len(ps) > 1 else "")
        if b not in big:
            continue
        tag = f"{b['name']} · " if len(big) > 1 else ""
        view = b["all"]
        if z["n"] >= 3:
            print(proof(f"{tag}첫 사망이 몰린 때: **{clock(z['from'] * 1000)}~{clock(z['to'] * 1000)}, {len(ps)}트 중 {z['n']}트** · " + ", ".join(f"{go(k, of.get(k) and f'{view}&type=damage-taken&ability={of[k]}')} {c}트" for k, c in z["skills"])))
            if z["before"][0] * 5 >= len(ps):
                print(proof(f"{tag}그보다 먼저 첫 사망이 난 트라이: **{z['before'][0]}트** · " + ", ".join(f"{go(k, of.get(k) and f'{view}&type=damage-taken&ability={of[k]}')} {c}트" for k, c in z["before"][1])))
        if "over" in z:
            print(proof(f"{tag}{clock(z['to'] * 1000)}까지 아무도 안 죽은 {z['over'][0]}트는 보통 {z['over'][1]}% 남음, 나머지 {z['under'][0]}트는 {z['under'][1]}% 남음"))
        if "half" in z:
            print(proof(f"{tag}앞 {z['half'][0]}트 보통 {z['half'][1]}% 남음 → 뒤 {z['half'][0]}트 {z['half'][2]}% 남음"))
        if len(t["cells"]) >= 5:
            print(proof(f"{tag}나: 먼저 죽은 3명에 든 것 {go(str(t['in']) + '트 중 ' + str(t['early']) + '트', f'{view}&type=deaths&source={min(me)}')}"))
    best = furthest([f for f in fs if me & set(f["friendlyPlayers"] or [])] or fs)
    mark = next(f"{x['n']}트" for b in nights for x in b["pulls"] if x["no"] == best["id"])
    print(fact(f"화면은 {best['name']} {mark}(" + ("잡은 트라이" if best["kill"] else f"가장 멀리 간 트라이, {best['fightPercentage'] or 0:.0f}% 남음") + ")의 리플레이부터 나온다. 다른 트라이는 화면 맨 위의 전투 목록에서 고른다"))
    for x in death(code, best["id"], cs, 12).split("\n"):
        if x[:1] == VIEW or x.startswith(LINE + "- 공대: 첫 사망"):
            print(x.replace("- 공대: ", f"- {best['name']} {mark}: "))
    did(f"그날 전투 {len(fs)}개 전체: 어디서 막혔나", code, r["startTime"], ", ".join(n for n, x in came.items() if x), key=big and f"그날 전체|{big[0]['name']}")


def cmd_week(a):
    """한 주의 레이드 전체 성적과, 가장 아쉬운 킬 하나를 남과 비교한 것."""
    cs = characters(a.char)
    with ThreadPoolExecutor(3) as t:
        rows = list(t.map(lambda c: logs_of(c, 100, "code startTime endTime"), cs))
    if not any(rows):
        raise Stop("최근 공개 로그가 없음. 로그가 비공개인지, 올렸는지 확인이 필요함")
    begin = lambda sec: int(sec + 3600) // WEEK * WEEK - 3600      # 한국의 한 주는 목요일 아침 8시에 시작한다
    def raids(n, start):
        """그 주에 그 캐릭터가 참가한 레이드 전투. 여럿이 올린 같은 전투는 한 번만 센다."""
        codes = [r["code"] for r in rows[n] if start <= r["startTime"] / 1000 < start + WEEK]
        with ThreadPoolExecutor(3) as t:
            got = list(zip(codes, t.map(head, codes)))
        logs, keys = [], 0
        for code, r in got:
            fs = joined(code, cs[n]["name"])
            keys += sum(f["difficulty"] == 10 for f, _ in fs)
            logs.append((code, r["startTime"], [x for x in fs if x[0]["difficulty"] in (3, 4, 5)]))
        fights, twice = [], 0
        for code, t0, fs in sorted(logs, key=lambda x: -len(x[2])):
            # 올린 사람마다 PC 시계가 조금씩 달라 절반 넘게 겹치면 같은 전투로 본다
            new = [(t0 + f["startTime"], code, f, me) for f, me in fs
                   if not any(f["encounterID"] == g["encounterID"] and f["difficulty"] == g["difficulty"] and min(t0 + f["endTime"], s + g["endTime"] - g["startTime"]) - max(t0 + f["startTime"], s)
                              > min(f["endTime"] - f["startTime"], g["endTime"] - g["startTime"]) / 2 for s, _, g, _ in fights)]
            twice += bool(fs) and not new
            fights += new
        return sorted(fights, key=lambda x: x[0]), twice, keys

    def scores(pick, metric):
        """킬마다 (로그, 전투) → 점수, 역할, 전문화."""
        out = {}
        for code in dict.fromkeys(x[1] for x in pick):
            kills = [f for _, at, f, _ in pick if at == code and f["kill"]]
            if not kills:
                continue
            got = report(code, "rankings(compare:Parses,fightIDs:$f,playerMetric:%s)" % metric, f=[f["id"] for f in kills])["rankings"] or {}
            for g in got.get("data", []):
                f = next((x for x in kills if x["id"] == g["fightID"]), None)
                for k, v in g["roles"].items():
                    for x in v["characters"]:
                        if f and x["name"] == c["name"]:
                            out[code, f["id"]] = {"boss": (f["encounterID"], f["difficulty"]), "score": x.get("rankPercent"), "role": ROLE.get(k), "spec": x["spec"]}
        return out

    this = begin(time.time())
    for start in sorted({this} | {begin(r["startTime"] / 1000) for rs in rows for r in rs if r["startTime"] / 1000 < this}, reverse=True)[:9]:
        found = [raids(n, start) for n in range(len(cs))]
        if any(x[0] for x in found):
            break
    else:
        raise Stop("최근 공개 로그에 레이드가 없음")
    date = lambda sec: "%d월 %d일" % time.gmtime(sec + 9 * 3600)[1:3]
    when = "이번 주" if start == this else "마지막으로 레이드한 주"
    have = [i for i in range(len(cs)) if found[i][0]]
    if len(have) > 1:      # 어느 캐릭터인지 정해지지 않았으면 분석하지 않고 고르게 한다
        print(f"{when}({date(start)}부터)에 레이드한 캐릭터가 {len(have)}개라 어느 캐릭터를 묻는 것인지 알 수 없음. 아직 분석하지 않았음")
        print(f"다음: 아래 표를 보여주고 \"{', '.join(cs[i]['name'] for i in have)} 중 어느 캐릭터를 볼까요?\"라고만 묻는다. 대답을 들으면 week --char <이름>을 실행한다")
        print(COPY + f"\n\n**{when} 내 캐릭터** ({date(start)} 목요일부터)\n\n" + table("캐릭터", "직업", "레이드"))
        for i in sorted(have, key=lambda i: -max(x[0] for x in found[i][0])):
            fs = found[i][0]
            lv = max(x[2]["difficulty"] for x in fs)
            all_, down = ({x[2]["encounterID"] for x in fs if x[2]["difficulty"] == lv and (x[2]["kill"] or not k)} for k in (0, 1))
            print(f"| {go(cs[i]['name'], link(fs[-1][1], 'last').split('?')[0])} | {cs[i].get('class') or '-'} | {LEVEL[lv]} {len(all_)}곳 중 {len(down)}곳 킬, 전투 {len(fs)}번 |")
        return
    one = have[0]
    c, (pick, twice, keys) = cs[one], found[one]
    _mine.add(c["name"])
    dead = collections.defaultdict(list)
    for code in dict.fromkeys(x[1] for x in pick):      # 내가 참가한 전투만 받는다. 로그 전체를 받으면 조회 점수가 몇 배 든다
        fs = [f for _, at, f, _ in pick if at == code]
        who, at = set().union(*(f["friendlyPlayers"] for f in fs)), fs[0]["startTime"]
        while at is not None:
            e = report(code, "events(fightIDs:$f,dataType:Deaths,startTime:$s,endTime:$e,limit:10000){data nextPageTimestamp}", f=[f["id"] for f in fs], s=at, e=fs[-1]["endTime"])["events"]
            for x in e["data"]:
                if x["type"] == "death" and x.get("targetID") in who:
                    dead[code, x["fight"]].append(x)
            at = e["nextPageTimestamp"]
    fights = []      # (시각, 로그, 전투, 몇 번째로 죽었나, 내 번호)
    for t, code, f, me in pick:
        ds = sorted(dead[code, f["id"]], key=lambda x: x["timestamp"])
        fights.append((t, code, f, next((i for i, x in enumerate(ds) if x["targetID"] == me), None), me))
    now = scores(pick, "dps")
    roles = collections.Counter(x["role"] for x in now.values())
    if roles:
        role = roles.most_common(1)[0][0]
    else:
        p = load(fights[-1][1], fights[-1][2]["id"])
        role = p["who"][mine(p, c["name"])]["role"]
    metric = "hps" if role == "힐러" else "dps"
    if metric == "hps":
        now = scores(pick, metric)
    before = scores(raids(one, start - WEEK)[0], metric)
    top = lambda s, k: max((round(x["score"]) for x in s.values() if x["boss"] == k and x["role"] == role and x["score"] is not None), default=None)

    boss = collections.OrderedDict()
    for _, code, f, at, me in fights:
        boss.setdefault((f["encounterID"], f["difficulty"]), []).append((code, f, at, me))
    level = lambda k: k[1]
    order = sorted(boss, key=lambda k: -level(k))
    show = [k for k in order if level(k) == level(order[0])]
    for lv in sorted({level(k) for k in order}, reverse=True)[1:]:      # 표가 길어지면 낮은 난이도는 한 줄로 줄인다
        more = [k for k in order if level(k) == lv]
        if len(show) + len(more) <= 8:
            show += more
    old, word = any(top(before, k) is not None for k in show), "힐 점수" if role == "힐러" else "딜 점수"
    lines = [table("네임드", "결과", word, *(["지난주"] if old else []), "먼저 죽음")]
    board = []
    view = "&type=healing" if role == "힐러" else "&type=damage-done"

    def past(k):
        """지난주 최고 점수를 낸 킬에서 내 기록."""
        code, fight = max((x["score"], at) for at, x in before.items() if x["boss"] == k and x["role"] == role and x["score"] is not None)[1]
        me = [x["id"] for x in head(code)["masterData"]["actors"] if x["name"] == c["name"]]
        return link(code, fight) + (f"&source={me[0]}" if len(me) == 1 else "") + view

    for k in show:
        fs = boss[k]
        n, kills, s, last = len(fs), [x for x in fs if x[1]["kill"]], top(now, k), top(before, k)
        if not kills:
            res = f"{n}트, 가장 멀리 {min(x[1]['fightPercentage'] or 100 for x in fs):.0f}% 남음"
        elif n == 1:
            res = "한 번에 킬"
        else:
            res = f"{n}트 만에 킬" if len(kills) == 1 and fs[-1][1]["kill"] else f"{n}트 중 {len(kills)}트 킬"
        code, f, _, me = (kills or fs)[-1]
        first, all_ = sum(x[2] is not None and x[2] < 3 for x in fs), f"{link(code, 'last').split('?')[0]}?boss={k[0]}&difficulty={k[1]}&type=deaths&source={me}"
        board.append({"name": f"{f['name']} {LEVEL[k[1]]}", "url": f"{link(code, f['id'])}&source={me}{view}" if kills else all_, "res": res, "score": s, "last": last, "first": first, "n": n})
        name = go(f"{f['name']} {LEVEL[k[1]]}", f"{link(code, f['id'])}&source={me}{view}" if kills else all_)
        lines.append(f"| {name} | {res} | {f'{bar(s)} **{s}점**' if s is not None else '–'} |" + (f" {go(f'{last}점', past(k)) if last is not None else '–'} |" if old else "")
                     + f" {go(f'{n}번 중 {first}번', first and kills and all_)} |")
    rest = []
    for lv in sorted({level(k) for k in order if k not in show}, reverse=True):
        ks = [k for k in order if level(k) == lv]
        v = [top(now, k) for k in ks if top(now, k) is not None]
        rest.append(f"{LEVEL[lv]}은 네임드 {len(ks)}곳 중 {sum(any(x[1]['kill'] for x in boss[k]) for k in ks)}곳 킬" + (f", {word} {min(v)}~{max(v)}점" if v else ""))
    pic = f"\n**{c['name'] + ' ' if len(saved()) > 1 else ''}{when} 성적** ({date(start)} 목요일부터)\n\n" + "\n".join(lines) + "\n\n" + "".join(x + "\n" for x in rest) + "네임드를 누르면 그 기록이 열려요."

    if len(cs) > 1:
        print(f"등록한 캐릭터 {len(cs)}개 중 그 주에 레이드한 것은 {c['name']}뿐이라 묻지 않고 분석함. 답의 첫 줄에 어느 캐릭터인지 쓸 것")
    print(f"{c['name']} · {role} · {date(start)}부터 한 주" + ("" if start == this else f" (이번 주인 {date(this)}부터는 공개된 레이드 로그가 없음. 답의 첫 줄에 밝힐 것)"))
    print(f"본 로그 {len({x[1] for x in pick})}개, 전투 {len(fights)}번" + (f" · 같은 레이드를 다른 사람이 올린 로그 {twice}개는 겹쳐서 뺌" if twice else "") + (f" · 쐐기 {keys}판은 보지 않음" if keys else ""))
    specs = collections.Counter(x["spec"] for x in now.values() if x["role"] == role)
    other = sum(x["role"] != role for x in now.values())
    print("킬한 전문화: " + (", ".join(f"{s} {n}번" for s, n in specs.most_common()) or "없음") + (f" · 다른 역할로 잡은 {other}번은 점수에서 뺌" if other else ""))
    if role == "탱커":
        print("주의: 탱커 점수는 딜만 본 것이다. 낮다고 탱킹을 못한 것이 아니다")
    # 남과 비교하면 조회 점수가 많이 들어 한 판만 고른다. 가장 높은 난이도에서 점수가 가장 낮은 킬, 킬이 없으면 가장 오래 간 전투
    low = [(k, x) for k, x in now.items() if x["role"] == role and x["score"] is not None]
    killed = [x for x in fights if x[2]["kill"]]
    if low:
        code, fight = min(low, key=lambda x: (-x[1]["boss"][1], x[1]["score"]))[0]
    else:
        _, code, f, _, _ = max(killed or fights, key=lambda x: (x[2]["difficulty"], x[2]["endTime"] - x[2]["startTime"]))
        fight = f["id"]
    all_ = report(code, "fights(killType:Encounters){id name difficulty kill fightPercentage startTime endTime}")["fights"]
    f = next(x for x in all_ if x["id"] == fight)
    same = [x["id"] for x in all_ if (x["name"], x["difficulty"]) == (f["name"], f["difficulty"])]
    mark = f"{f['name']} {LEVEL.get(f['difficulty'], '')} " + (f"{same.index(fight) + 1}트" if len(same) > 1 else "").strip()
    print(fact(f"{c['name']} · {role} · {date(start)}부터 한 주" + ("" if start == this else f". 이번 주({date(this)}부터)는 공개된 레이드 로그가 없어 마지막으로 레이드한 주를 봄. 답의 첫 줄에 밝힐 것"),
               len(cs) > 1 and f"캐릭터 {len(cs)}개 중 그 주에 레이드한 것은 {c['name']}뿐. 답의 첫 줄에 이름을 쓸 것", other and f"다른 역할로 잡은 {other}번은 점수에서 뺌", *rest))
    print(proof(*[f"{go(b['name'], b['url'])}: {b['res']}" + (f", {word} **{b['score']}점**" if b["score"] is not None else "") + (f"(지난주 {b['last']}점)" if b["last"] is not None and b["score"] is not None else "") for b in board]))
    print(fact(f"아래 비교는 {mark}. {'가장 높은 난이도에서 점수가 가장 낮은 킬이라' if low else '점수가 아직 없는 킬이라' if killed else '킬이 없어 가장 오래 간 전투라'} 골랐고, 다른 네임드는 점수만 봤음"))
    print(f"\n== 비교한 전투: {mark} ({'가장 높은 난이도에서 점수가 가장 낮은 킬' if low else '점수가 아직 없는 킬' if killed else '킬이 없어 가장 오래 간 전투'})")
    hit = [k for k in boss if level(k) == level(order[0])]
    down = sum(any(x[1]["kill"] for x in boss[k]) for k in hit)
    board = {"past": start != this, "title": f"{when}, {LEVEL[level(order[0])]} {len(hit)}곳 중 {down}곳을 잡았습니다", "who": c["name"], "role": role, "when": f"{date(start)} 목요일부터 한 주", "word": word, "list": board, "rest": rest,
             "foot": FOOT}
    try:
        cmd_compare(argparse.Namespace(code=code, fight=fight, char=c["name"], week=pic, board=board))
    except Spent:
        print(f"{COPY}\n{pic}\n\n성적까지만 받았고 가장 아쉬운 킬의 비교는 한도가 막혀 못 했다고 말한다")
        raise
    except Stop as e:
        print(f"이 트라이는 비교하지 못함: {e}\n{COPY}\n{pic}")
    did(f"{c['name']} {date(start)}부터 한 주: 성적과 가장 아쉬운 트라이", str(start), start * 1000, key=f"한 주|{c['name']}")


def last_seconds(p, secs, end, full, url):
    """죽기 직전 여섯 줄. 그 앞에 크게 맞은 때가 있으면 한 줄 더한다."""
    hurt = lambda t: sum(v for _, v in secs[t]["hit"].values())
    ts = sorted(t for t in secs if secs[t]["hp"] or t == end)
    tail = ts[-6:]
    before = max(ts[:-6], key=hurt, default=None)
    if before is not None and hurt(before) > 1.5 * statistics.median(map(hurt, tail)):
        tail.insert(0, before)
    worst, stack, rows, linked = max(tail, key=hurt), {}, [], set()
    for t in sorted(secs):
        for i, v in secs[t]["debuff"].items():
            stack[p["names"].get(i)] = 0 if v == "풀림" else int(v[:-2])
        if t not in tail:
            continue
        hits = sorted(((v, n, p["names"].get(i, "?"), i) for i, (n, v) in secs[t]["hit"].items()), reverse=True)
        # 늘 맞는 약한 피해는 뺀다. 죽은 순간만 약해도 적는다
        hits = [h for h in hits[:2] if h[0] >= max(.05 * full, hits[0][0] / 2)] or (hits[:1] if t == end else [])
        said = []
        for v, n, name, i in hits:      # 기술마다 처음 나올 때만 링크를 건다
            said.append(f"{go(name, i not in linked and url.replace('type=deaths', f'type=damage-taken&ability={i}'))}{f' {n}번' if n > 1 else ''} {man(v)}" + (f" ({stack[name]}중첩)" if stack.get(name, 0) > 1 else ""))
            linked.add(i)
        text = ", ".join(said)
        low = min(secs[t]["hp"], default=0)
        rows.append(f"| {clock(t * 1000)} | {'💀' if t == end else f'{bar(low)} {low:.0f}%'} | {f'**{text}**' if text and t == worst else text} |")
    num = p["fight"]
    return f"**{go(f'{nth(p)}, {clock(end * 1000)}에 죽기 직전', url)}**\n\n{table('시각', '체력', '크게 맞은 것')}\n" + "\n".join(rows)


def gone(ds):
    """사람마다 마지막으로 죽은 것만. 전투 부활로 살아난 사람을 두 번 세지 않는다."""
    last = {x["targetID"]: n for n, x in enumerate(ds)}
    return [x for n, x in enumerate(ds) if last[x["targetID"]] == n]


def killed(p, x):
    return slain(x, p["names"], {i: a["name"] for i, a in p["actors"].items()})


def crew(p, ds, me):
    """전투 하나를 공대 눈으로 볼 때 쓰는 자료."""
    f, t0 = p["f"], p["f"]["startTime"]
    return {"title": f"{nth(p)}", "boss": f"{f['name']} {LEVEL.get(f['difficulty'], '')}", "no": p["fight"], "n": nth(p), "result": "킬" if f["kill"] else f"{f['fightPercentage'] or 0:.0f}% 남음", "len": (f["endTime"] - t0) / 1000,
            "cls": {w["name"]: w["class"] for w in p["who"].values()}, "people": len(p["who"]), "s": t0, "log": link(p["code"], p["fight"]), "source": me, "me": p["who"][me]["name"] if me in p["who"] else None,
            "deaths": [[(x["timestamp"] - t0) // 100 / 10, killed(p, x), x["targetID"] == me, x.get("killingAbilityGameID"), side(p["who"][x["targetID"]]), p["who"][x["targetID"]]["name"]] for x in ds]}


def death(code, fight, name, sec):
    """전투 하나에서 내가 죽기 직전의 기록을 글로 돌려준다."""
    out, pics, falls = [], [], []
    print = lambda *x, sep=" ": out.append(sep.join(map(str, x)))
    p = load(code, fight)
    f, me = p["f"], mine(p, name, False)
    t0, nm = f["startTime"], lambda i: f"{p['names'].get(i, '?')}({i})" if i else "알 수 없음"
    ds = [x for x in events(p["code"], p["fight"], "dataType:Deaths", t0, f["endTime"]) if x["type"] == "death" and x.get("targetID") in p["who"]]
    print(title(p))
    raid = crew(p, ds, me)
    try:
        raid["day"] = evening(p["code"], name)
    except Spent:
        pass
    if ds:
        try:
            casts = cast_log(p)
            aim = aims(p, casts)
            raid["aim"] = targets(p, ds, me, aim)
            print(at_work(raid["aim"], max(0, ds[0]["timestamp"] - t0 - 5000)))
            raid["replay"] = moves(p, ds, me, ds[0]["timestamp"] - t0, aim, casts)
        except Spent:
            pass

    def show(more):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            screen("fight", f"{p['code']}-{p['fight']}-전투", {**raid, **more}, f"▶ {nth(p)} 리플레이 보기" if "replay" in raid else f"{nth(p)} 화면으로 보기")
        print(buf.getvalue().rstrip())
        bundle(p["code"])
    if ds:
        print("먼저 죽은 5명:", ", ".join(f"{clock(x['timestamp'] - t0)} {'나' if x['targetID'] == me else p['who'][x['targetID']]['role']} {killed(p, x)}({x.get('killingAbilityGameID')})" for x in ds[:5]))
        worst = collections.Counter(killed(p, x) for x in ds).most_common(4)
        end = gone(ds)
        half = end[math.ceil(len(p["who"]) / 2) - 1] if len(end) >= len(p["who"]) / 2 else None
        print(proof(f"공대: 첫 사망 {go(clock(ds[0]['timestamp'] - t0), link(p['code'], p['fight']) + '&type=deaths')} {side(p['who'][ds[0]['targetID']])}, {killed(p, ds[0])}" + (f" · {clock(half['timestamp'] - t0)}에 절반이 죽음" if half else f" · {len(end)}명 죽음")),
              *([proof("그다음 죽은 순서: " + ", ".join(f"{clock(x['timestamp'] - t0)} {'나' if x['targetID'] == me else side(p['who'][x['targetID']])} {killed(p, x)}" for x in ds[1:6]))] if len(ds) > 2 else []), sep="\n")
        print(fact(title(p), f"  공대 첫 사망 {clock(ds[0]['timestamp'] - t0)} {side(p['who'][ds[0]['targetID']])}, {killed(p, ds[0])}({ds[0].get('killingAbilityGameID')}) · 죽은 사람 {len(end)}명{f'(부활했다가 다시 죽은 것까지 {len(ds)}번)' if len(ds) > len(end) else ''}, 많이 죽은 기술 {', '.join(f'{n} {c}번' for n, c in worst)}"))
    if not any(x["targetID"] == me for x in ds):
        no = "내 캐릭터가 없는 전투라 공대만 봄" if me is None else "나는 안 죽음"
        print("이 전투에 내 캐릭터가 없음" if me is None else "이 전투에서 내 사망 없음")
        print(fact(f"  {no}" if me is None else f"  이 전투에서 {no}"), proof(ds and f"[{nth(p)}]({link(p['code'], p['fight'])}&type=deaths): 공대 첫 사망 {clock(ds[0]['timestamp'] - t0)}, {killed(p, ds[0])}. {no}"), sep="\n")
        show({})
        return "\n".join(out)
    print("전체 사망 순서:", ", ".join(f"{clock(x['timestamp'] - t0)} {'나' if x['targetID'] == me else p['who'][x['targetID']]['role']}" for x in ds[:12]))
    for n, x in enumerate(ds, 1):
        if x["targetID"] != me:
            continue
        order, end = n, x["timestamp"]
        begin = max(t0, end - sec * 1000)
        print(f"\n== {clock(end - t0)}에 {n}번째로 사망 · 마지막 기술 {killed(p, x)}({x.get('killingAbilityGameID')}). 직전 {sec}초")
        full = 0
        secs, taken, healed = collections.defaultdict(lambda: {"hp": [], "hit": {}, "debuff": {}, "cast": collections.Counter()}), collections.Counter(), collections.Counter()
        at = lambda e: secs[int((e["timestamp"] - t0) // 1000)]
        for e in events(p["code"], p["fight"], f"dataType:All,targetID:{me},includeResources:true", begin, end):
            i = e.get("abilityGameID")
            if e.get("targetID") != me:
                continue
            if e.get("maxHitPoints") and e.get("resourceActor") == 2:
                at(e)["hp"].append(100 * e.get("hitPoints", 0) / e["maxHitPoints"])
                full = max(full, e["maxHitPoints"])
            got = e.get("amount", 0) + e.get("absorbed", 0)
            if e["type"] == "damage" and got:
                taken[i] += got
                n, v = at(e)["hit"].get(i, (0, 0))
                at(e)["hit"][i] = (n + 1, v + got)
            elif e["type"] == "heal" and e.get("amount"):
                healed[e.get("sourceID") == me] += e["amount"]
            elif e["type"] in ("applydebuff", "applydebuffstack", "removedebuffstack"):
                at(e)["debuff"][i] = f"{e.get('stack', 1)}중첩"
            elif e["type"] == "removedebuff" and e["timestamp"] < end - 100:      # 죽으면서 한꺼번에 풀린 것은 뺀다
                at(e)["debuff"][i] = "풀림"
        for e in events(p["code"], p["fight"], f"dataType:Casts,sourceID:{me}", begin, end):
            if e["type"] == "cast" and e.get("sourceID") == me and e.get("abilityGameID") != 1:
                at(e)["cast"][e["abilityGameID"]] += 1
        times = lambda n: f"×{n}" if n > 1 else ""
        print("전투 시각 | 체력(그 1초 안의 최고~최저) | 맞은 기술 | 디버프 | 내가 쓴 기술(자동 발동도 섞임)")
        for t in sorted(secs):
            x = secs[t]
            print(f"{clock(t * 1000)} | " + (f"{max(x['hp']):.0f}~{min(x['hp']):.0f}%" if x["hp"] else "-"),
                  ", ".join(f"{nm(i)}{times(n)} {man(v)}" for i, (n, v) in sorted(x["hit"].items(), key=lambda h: -h[1][1])) or "-",
                  ", ".join(f"{nm(i)} {v}" for i, v in x["debuff"].items()) or "-",
                  ", ".join(f"{nm(i)}{times(n)}" for i, n in x["cast"].items()) or "-", sep=" | ")
        print("맞은 기술 합계:", ", ".join(f"{nm(i)} {man(v)}" for i, v in taken.most_common(6)) or "없음")
        print(f"받은 힐: 남이 {man(healed[False])}, 스스로 {man(healed[True])}")
        if not any(secs[t]["hp"] or secs[t]["hit"] for t in secs):
            print("죽기 직전의 피해와 체력 기록이 로그에 없음. 왜 죽었는지는 이 로그로 알 수 없다고 말하고, 전투 링크를 준다")
            continue
        pics.append(last_seconds(p, secs, int((end - t0) // 1000), full, f"{link(p['code'], p['fight'])}&type=deaths&source={me}"))
        falls.append((order, end, dict(secs), taken, healed))
    # 40초에 한 번보다 드물게 쓴 기술의 시각. 생존기를 언제 썼는지 본다
    run = sorted({(e["timestamp"], e["abilityGameID"]) for e in events(p["code"], p["fight"], f"dataType:Casts,sourceID:{me}", t0, f["endTime"])
                  if e["type"] == "cast" and e.get("sourceID") == me and e.get("abilityGameID") not in (None, 1)})
    used, auto = collections.defaultdict(list), automatic([run])
    for t, i in run:
        if clock(t - t0) not in used[i]:
            used[i].append(clock(t - t0))
    for x in ds:
        before = [(t, i) for t, i in run if t < x["timestamp"] and i not in auto]
        if x["targetID"] == me and before:
            t, i = before[-1]
            print(f"\n{clock(x['timestamp'] - t0)}에 죽기 전 마지막으로 쓴 기술: {nm(i)} {clock(t - t0)}, {(x['timestamp'] - t) / 1000:.0f}초 전")
    rare = {i: v for i, v in used.items() if len(v) <= max(1, (f["endTime"] - t0) / 40000)}
    print("\n이 전투에서 가끔 쓴 기술과 시각(생존기, 큰 기술, 물약):", "; ".join(f"{nm(i)} {' '.join(v)}" for i, v in sorted(rare.items(), key=lambda r: r[1][0])) or "없음")
    # 빼놓은 것을 알리지 않으면 "안 썼다"로 읽힌다
    print("이보다 자주 쓴 기술과 횟수(마지막으로 쓴 시각):", "; ".join(f"{nm(i)} {len(v)}번({v[-1]})" for i, v in sorted(used.items(), key=lambda r: len(r[1])) if i not in rare) or "없음")
    print(COPY + "\n\n" + "\n\n".join(pics))
    for n, end, secs, taken, healed in falls[-1:]:
        worst = taken.most_common(1)[0][0]
        # 맞는 기술과 쌓이는 디버프는 이름이 같아도 번호가 다를 수 있다
        peer, said_ = peers(p, me, worst, next((i for x in secs.values() for i in x["debuff"] if p["names"].get(i) == p["names"].get(worst)), worst), end)
        if said_:
            print(said_)
        one, last = lambda i: p["names"].get(i, "?"), int((end - t0) // 1000)
        big = one(taken.most_common(1)[0][0])
        stack, rows = None, []
        for t in range(min(secs), last + 1):
            x = secs.get(t) or {"hp": [], "hit": {}, "debuff": {}, "cast": {}}
            for i, v in x["debuff"].items():
                if one(i) == big:
                    stack = 0 if v == "풀림" else int(v[:-2])
            rows.append({"t": t, "hi": max(x["hp"], default=None), "lo": 0 if t == last else min(x["hp"], default=None), "stack": stack,
                         "hits": sorted(([one(i), k, v] for i, (k, v) in x["hit"].items()), key=lambda h: -h[2]),
                         "cast": list(dict.fromkeys(one(i) for i in x["cast"] if i not in auto))})
        sum_, url = sum(taken.values()) or 1, f"{link(p['code'], p['fight'])}&source={me}"
        lows = [min(secs[t]["hp"]) for t in sorted(secs) if secs[t]["hp"] and t < last][-5:]
        said_ = [(t, i) for t, i in run if t < end and i not in auto][-1:]
        print(proof(f"{go(nth(p) + ' ' + clock(end - t0), url + '&type=deaths')}에 공대에서 {n}번째로 사망. 직전 {sec}초 피해의 " + ", ".join(f"**{100 * v / sum_:.0f}%가 {go(one(i), url + f'&type=damage-taken&ability={i}')}**" if k == 0 else f"{100 * v / sum_:.0f}%가 {one(i)}" for k, (i, v) in enumerate(taken.most_common(2))),
                   peer and f"{big} {peer['unit'] if peer['unit'] == '중첩' else '맞은 횟수'}: 나 **{peer['me']}**, 다른 {peer['role']} {', '.join(map(str, sorted(peer['refs'], reverse=True)))}",
                   f"죽기 전 체력(1초마다 최저): {' → '.join(f'{x:.0f}%' for x in lows)} → 사망" + (f" · 마지막으로 쓴 기술은 {one(said_[0][1])}({(end - said_[0][0]) / 1000:.0f}초 전)" if said_ else "")))
        late = [(max(t for t, k in run if k == i and t < end), i) for i in rare if any(k == i and t < end for t, k in run) and one(i) not in {one(k) for k in auto}]
        print(fact(f"  내 사망 {clock(end - t0)}: 많이 맞은 것 " + ", ".join(f"{nm(i)} {man(v)}" for i, v in taken.most_common(4)) + f" · 받은 힐 남이 {man(healed[False])}, 스스로 {man(healed[True])}",
                   "  가끔 쓰는 기술을 마지막으로 쓴 때(쿨타임은 로그에 없음): " + ", ".join(f"{one(i)} {(end - t) / 1000:.0f}초 전" for t, i in sorted(late, reverse=True)[:6])))
        show({"mine": {"rare": [[one(i), int((t - t0) // 1000), round((end - t) / 1000)] for t, i in sorted(late, reverse=True)[:6]], "main": big, "end": last, "order": n, "secs": rows, "peer": peer, "taken": [[one(i), v] for i, v in taken.most_common(6)], "all": sum_, "heal": [healed[False], healed[True]],
                       "cut": window(t0, max(0, end - t0 - sec * 1000), min(f["endTime"], end + 1000) - t0)}})
    return "\n".join(out)


def peers(p, me, i, debuff, end):
    """나를 가장 많이 때린 기술에 같은 역할의 다른 사람은 내가 죽기 전까지 몇 번 맞았나. 비교할 사람이 없으면 없음."""
    same = [n for n, w in p["who"].items() if side(w) == side(p["who"][me]) and n != me]
    if not same:
        return None, None
    hits, most = collections.Counter(), collections.Counter()
    for x in events(p["code"], p["fight"], f"dataType:DamageTaken,abilityID:{i}", p["f"]["startTime"], end):
        if x["type"] == "damage" and x.get("targetID") in p["who"] and x.get("amount", 0) + x.get("absorbed", 0):
            hits[x["targetID"]] += 1
    for x in events(p["code"], p["fight"], f"dataType:Debuffs,abilityID:{debuff}", p["f"]["startTime"], end):
        if x["type"] in ("applydebuff", "applydebuffstack") and x.get("targetID") in p["who"]:
            most[x["targetID"]] = max(most[x["targetID"]], x.get("stack", 1))
    stack = most[me] > 2
    got = most if stack else hits
    say = (f"\n{p['names'].get(i, '?')}에 {'가장 많이 쌓인 중첩' if stack else '맞은 횟수'}(내가 죽기 전까지): 나 {got[me]}, 다른 {side(p['who'][me])} {len(same)}명은 {', '.join(str(got[n]) for n in sorted(same, key=lambda n: -got[n]))}")
    return {"role": side(p["who"][me]), "unit": "중첩" if stack else "번", "me": got[me], "refs": [got[n] for n in same]}, say


def cmd_death(a):
    code, name = code_of(a.code), [c["name"] for c in characters(a.char)]
    with ThreadPoolExecutor(3) as t:
        print(("\n\n" + "=" * 40 + "\n").join(t.map(lambda n: death(code, n, name, a.sec), a.fight.split(",")[:6])))
    ps = [load(code, n) for n in a.fight.split(",")[:6]]
    said(ps, "죽기 직전", name)


def automatic(runs):
    """직접 누르지 않은 기술의 번호. 같은 기술이 0.7초 안에 거듭 나오면 그렇게 본다. runs는 전투별 (시각, 번호) 목록."""
    quick, last = collections.defaultdict(list), {}
    for n, run in enumerate(runs):
        for t, i in sorted(run):
            if (n, i) in last:
                quick[i].append(t - last[n, i] < 700)
            last[n, i] = t
    return {i for i, v in quick.items() if sum(v) > .2 * len(v)}


def side(w):
    """탱커, 힐러, 근딜, 원딜."""
    if w["role"] != "딜러":
        return w["role"]
    return "근딜" if w["class"] in MELEE and w["spec"] not in RANGED_SPEC or w["spec"] in MELEE_SPEC else "원딜"


def stopped(evs, me, t1):
    """시작하고 끝내지 못한 시전의 비율(%). 시전 시간이 있는 기술을 거의 안 쓰면 없음."""
    done, begun = collections.defaultdict(list), set()
    for e in evs:
        if e.get("sourceID") == me and e["type"] == "cast":
            done[e["abilityGameID"]].append(e["timestamp"])
        elif e.get("sourceID") == me and e["type"] == "begincast" and e["timestamp"] < t1 - 3000:
            begun.add((e["abilityGameID"], e["timestamp"]))
    if len(begun) < 15:
        return None
    lost = 0
    for i, t in begun:
        again = min([u for j, u in begun if j == i and u > t] or [t1])
        lost += not any(t <= u <= min(again, t + 8000) for u in done[i])
    return 100 * lost / len(begun)


def measure(code, fight, who, until=None, p=None):
    """한 사람의 시전, 버프 유지율, 피해나 힐, 자원을 잰다. until이 있으면 그 길이(ms)까지만 본다."""
    p = p or load(code, fight)
    f, me = p["f"], mine(p, who)
    t0, t1 = f["startTime"], f["endTime"] if until is None else min(f["endTime"], f["startTime"] + until)
    ms = t1 - t0
    span = "fightIDs:$f,startTime:$s,endTime:$e"
    healer = p["who"][me]["role"] == "힐러"
    # 힐량은 공대가 맞은 만큼만 나온다. 힐러는 공대 전체도 함께 본다
    team = f"team:table({span},dataType:Healing) hurt:table({span},dataType:DamageTaken) " if healer else ""
    d = report(code, team + f"""buffs:table({span},dataType:Buffs,sourceID:{me}) dmg:table({span},dataType:DamageDone,sourceID:{me})
      on:table({span},dataType:DamageDone,sourceID:{me},viewBy:Target)
      heal:table({span},dataType:Healing,sourceID:{me}) taken:table({span},dataType:DamageTaken,sourceID:{me})
      ints:table({span},dataType:Interrupts,sourceID:{me}) disp:table({span},dataType:Dispels,sourceID:{me})""", f=[fight], s=t0, e=t1)
    seen, casts, times, when = set(), collections.Counter(), [], []
    for e in events(code, fight, f"dataType:Casts,sourceID:{me}", t0, t1):
        key = (e.get("abilityGameID"), e["timestamp"])      # 같은 순간에 두 번 적힌 같은 기술은 한 번으로 센다
        if e["type"] == "cast" and e.get("sourceID") == me and key not in seen and key[0] != 1:
            seen.add(key)
            casts[key[0]] += 1
            times.append(e["timestamp"])
            when.append((e["timestamp"] - t0, key[0]))
    gain, lost, flow = collections.Counter(), collections.Counter(), []
    for e in events(code, fight, f"dataType:Resources,sourceID:{me}", t0, t1):
        if e.get("resourceChangeType") and e.get("targetID") == me:       # 0은 마나라 뺀다
            gain[e["resourceChangeType"]] += e.get("resourceChange", 0)
            lost[e["resourceChangeType"]] += e.get("waste", 0)
            flow.append((e["timestamp"] - t0, e["resourceChangeType"], e.get("resourceChange", 0), e.get("waste", 0)))
    res = max(gain, key=gain.get) if gain else None
    times.sort()
    kind, swing, broke = side(p["who"][me]), [], None
    if kind in ("탱커", "근딜"):      # 평타가 끊긴 때는 보스와 떨어져 있던 때다
        swing = sorted({e["timestamp"] - t0 for e in events(code, fight, f"dataType:DamageDone,sourceID:{me},abilityID:1", t0, t1) if e.get("sourceID") == me and e["type"] == "damage"})
    if kind == "원딜":
        broke = stopped(events(code, fight, f"dataType:Casts,sourceID:{me}", t0, t1), me, t1)
    total = lambda k: sum(x.get("total", 0) for x in d[k]["data"].get("entries", []))
    count = lambda k: sum(x.get("total", 0) for g in d[k]["data"].get("entries", []) for y in g.get("entries", []) for x in y.get("details", []))
    out = {"DPS": total("dmg") / ms * 1000, "HPS": total("heal") / ms * 1000, "초당 받은 피해": total("taken") / ms * 1000,
           "분당 시전": len(times) / ms * 60000, "손 놓은 시간 %": 100 * sum(b - a - 1500 for a, b in zip(times, times[1:]) if b - a > 2500) / ms,
           "차단": count("ints"), "해제": count("disp")}
    if gain:
        out["자원 낭비 %"] = 100 * lost[res] / max(1, gain[res])      # resourceChange에는 버린 것도 들어 있다
    if swing:
        out["보스와 떨어진 시간 %"] = 100 * sum(b - a for a, b in zip([0] + swing, swing + [ms]) if b - a > 5000) / ms
    if broke is not None:
        out["캔슬한 캐스팅 %"] = broke
    if healer:
        over = sum(x.get("overheal", 0) for x in d["heal"]["data"].get("entries", []))
        out["오버힐 %"] = 100 * over / max(1, total("heal") + over)
        out["공대 힐 중 비중 %"] = 100 * total("heal") / max(1, total("team"))
        out["공대가 초당 받은 피해"] = total("hurt") / ms * 1000
        out["힐러 수"] = sum(w["role"] == "힐러" for w in p["who"].values())
    rate = lambda k: {x["guid"]: (x["name"], 100 * x["total"] / max(1, total(k))) for x in d[k]["data"].get("entries", []) if "guid" in x}
    return {"ms": ms, "when": when, "swing": swing, "t0": t0, "at": f"{link(code, fight)}&source={me}", "cut": window(t0, 0, ms) if t1 < f["endTime"] else "", "flow": [(t, g, w) for t, k, g, w in flow if k == res],
            "res": res, "npc": {x["guid"]: x["id"] for x in d["on"]["data"].get("entries", []) if "guid" in x and "id" in x},
            "on": {x["guid"]: (x["name"], x["total"] / ms * 1000) for x in d["on"]["data"].get("entries", []) if "guid" in x},
            "sum": out, "aug": any(w["spec"] == "Augmentation" for w in p["who"].values()), "names": p["names"], "casts": {i: n / ms * 60000 for i, n in casts.items()},
            "buffs": {b["guid"]: (b["name"], 100 * min(1, b["totalUptime"] / ms)) for b in d["buffs"]["data"].get("auras", [])},
            "part": rate("heal" if healer else "dmg")}


def alike(p, me, name):
    """비교할 사람. 킬이면 순위 상위 15~35%, 전멸이면 순위표 앞쪽에서 템렙이 가까운 사람을 고른다."""
    f, w = p["f"], p["who"][me]
    metric = "hps" if w["role"] == "힐러" else "dps"
    total, pct = 0, None
    if f["kill"]:
        r = report(p["code"], "rankings(compare:Parses,fightIDs:$f,playerMetric:%s)" % metric, f=[p["fight"]])["rankings"]
        c = [c for d in r["data"] for v in d["roles"].values() for c in v["characters"] if c["name"] == name]
        if c:
            total, pct = c[0]["totalParses"], c[0]["rankPercent"]
            w = {**w, "ilvl": c[0]["bracketData"] or w["ilvl"], "spec": c[0]["spec"]}
    lo, hi = int(total * .15), max(int(total * .35), 40) if total else 300
    pages = list(range(lo // 100 + 1, hi // 100 + 2))
    if len(pages) > 4:
        pages = [pages[int(i * (len(pages) - 1) / 3)] for i in range(4)]
    pool = []
    for n in pages:
        r = ranks("""query($i:Int!,$p:Int,$c:String,$s:String,$d:Int,$m:CharacterRankingMetricType){worldData{encounter(id:$i){characterRankings(className:$c,specName:$s,
          difficulty:$d,metric:$m,page:$p,includeCombatantInfo:true)}}}""",
                {"i": f["encounterID"], "p": n, "c": w["class"], "s": w["spec"], "d": f["difficulty"], "m": metric})["worldData"]["encounter"]["characterRankings"]
        rows = r.get("rankings") or []
        pool += [x for i, x in enumerate(rows) if not total or lo <= (n - 1) * 100 + i <= hi]
        if not r.get("hasMorePages"):
            break
    ms = f["endTime"] - f["startTime"]
    pool = [x for x in pool if x.get("report") and not x["report"]["code"].startswith("a:") and x["name"] != name
            and x["duration"] >= (.8 if f["kill"] else 1) * ms and (not f["kill"] or x["duration"] <= 1.2 * ms)]
    near = [x for x in pool if abs((x.get("bracketData") or 0) - w["ilvl"]) <= 3]
    near = near if len(near) >= REFS else sorted(pool, key=lambda x: abs((x.get("bracketData") or 0) - w["ilvl"]))[:3 * REFS]
    near.sort(key=lambda x: -len({t["talentID"] for t in x.get("talents") or []} & w["talents"]))
    return near, pct, w


def spread(v, refs):
    """내 값이 비교 대상 전체의 범위 밖일 때만 표시한다."""
    return "▼" if v < min(refs) else "▲" if v > max(refs) else " "


def said(ps, what, names):
    """전투 몇 개를 본 분석의 이름을 적어 둔다."""
    boss = f"{ps[0]['f']['name']} {LEVEL.get(ps[0]['f']['difficulty'], '')}".strip()
    who = sorted({w["name"] for p in ps for w in p["who"].values() if w["name"] in names})
    did(f"{boss} {', '.join(map(nth, ps))}: {what}", ps[0]["code"], head(ps[0]["code"])["startTime"], ", ".join(who), key=f"{what}|{boss}|{', '.join(who)}")


def cmd_compare(a):
    p = load(code_of(a.code), a.fight)
    raid_only(p)
    f, me = p["f"], mine(p, [c["name"] for c in characters(a.char)])
    name = p["who"][me]["name"]
    near, pct, w = alike(p, me, name)
    said([p], "잘한 사람과 비교", [name])
    length = f["endTime"] - f["startTime"]
    # 죽은 뒤에 일어나지 못했으면 죽기 전까지만 견준다. 섞으면 죽어서 못 쓴 것이 덜 쓴 것처럼 보인다
    died = [e["timestamp"] for e in events(p["code"], p["fight"], f"dataType:Deaths,targetID:{me}", f["startTime"], f["endTime"]) if e["type"] == "death" and e.get("targetID") == me]
    last = max((e["timestamp"] for e in events(p["code"], p["fight"], f"dataType:Casts,sourceID:{me}", f["startTime"], f["endTime"]) if e["type"] == "cast"), default=0)
    rose = ", ".join(clock(t - f["startTime"]) for t in died if last > t + 2000)      # 죽은 뒤에 다시 기술을 썼으면 살아난 것이다
    late = f"{clock(died[-1] - f['startTime'])}에 죽었고 {(f['endTime'] - died[-1]) / 1000:.0f}초 뒤에 전투가 끝남. 남은 시간이 짧아 빼지 않고 셈" if died and last <= died[-1] + 2000 and f["endTime"] - died[-1] < 15000 else None
    died = died[-1] - f["startTime"] if died and last <= died[-1] + 2000 and f["endTime"] - died[-1] >= 15000 and died[-1] - f["startTime"] >= 60000 else None
    m = {**measure(p["code"], p["fight"], name, died, p=p), "full": length}
    if w["role"] == "힐러":      # 힐러가 많으면 한 사람 몫이 작아진다. 힐러 수가 같은 공대부터 고른다
        def healers(x):
            try:
                q = p if x is None else load(x["report"]["code"], x["report"]["fightID"])
            except Spent:
                raise
            except Stop:
                return 99
            return sum(y["role"] == "힐러" for y in q["who"].values())
        far, ours = [], healers(None)
        with ThreadPoolExecutor(3) as t:
            while len(far) < min(len(near), 4 * REFS) and far.count(0) < REFS:      # 다 모이면 그만 찾는다. 로그마다 점수가 든다
                far += [abs(n - ours) for n in t.map(healers, near[len(far):len(far) + REFS])]
        near = [x for _, x in sorted(zip(far, near), key=lambda y: y[0])] + near[len(far):]      # 못 읽는 로그가 있으면 뒤에서 채운다

    def one(x):
        try:
            return x, measure(x["report"]["code"], x["report"]["fightID"], x["name"], died or (None if f["kill"] else length))
        except Stop as e:
            if "한도" in str(e):
                raise
            return x, None
    refs = []
    with ThreadPoolExecutor(3) as t:
        while near and len(refs) < REFS:
            batch, near = near[:REFS - len(refs)], near[REFS - len(refs):]
            refs += [r for r in t.map(one, batch) if r[1]]
    if len(refs) < 3:
        raise Stop(f"비교할 사람이 {len(refs)}명뿐이라 비교하지 않음")
    print(title(p))
    print(f"나: {w['class']} {w['spec']} ({w['role']}) 템렙 {w['ilvl']}" + (f" · 같은 전문화에서 상위 {100 - pct:.0f}% ({pct:.0f}점)" if pct is not None else ""))
    print(f"비교: 같은 네임드를 잡은 같은 전문화 {len(refs)}명 (템렙 " + ", ".join(str(x.get("bracketData")) for x, _ in refs) + ")"
          + (" · 순위 상위 15~35%" if pct is not None else f" · 순위표 앞쪽이라 잘하는 사람들임. 모두 처음 {clock(died or length)}까지만 셈"))
    if rose:
        print(f"내 사망: {rose}에 죽었다가 살아나 계속 싸움. 그 직후에 비는 것은 죽어 있던 시간이므로 이유를 묻지 말고 이것으로 설명한다")
    if died:
        print(f"💀 내가 {clock(died)}에 죽어 남은 {clock(length - died)} 동안 아무것도 못 했다. 아래 숫자는 나와 비교한 사람 모두 {clock(died)}까지만 센 것이라 죽은 것과 섞이지 않는다" + (". 점수에는 죽은 뒤도 들어 있다" if pct is not None else ""))
    R = [r for _, r in refs]
    healing = w["role"] == "힐러"
    view = "&type=healing" if healing else "&type=damage-done"
    url = lambda r, v: r["at"] + (v(r) if callable(v) else v) + r["cut"]
    raid = lambda r, v: r["at"].rsplit("&source=", 1)[0] + v + r["cut"]
    line = lambda name, get, show, v, **k: versus(name, get(m), [get(r) for r in R], show, url=url(m, v), urls=[url(r, v) for r in R], **k)
    print("비교한 사람(자세히 보여줄 때 붙인다):", " ".join(go(n, url(r, view)) for n, r in enumerate(R, 1)))
    diff = sorted(len(w["talents"] - {t["talentID"] for t in x.get("talents") or []}) for x, _ in refs if x.get("talents"))
    if w["talents"] and diff:
        print(f"특성: 내 {len(w['talents'])}개 중 비교한 사람에게 없는 것 " + ", ".join(f"{n}개" for n in diff)
              + (" (모두 나와 같은 빌드)" if not any(diff) else f" (나와 같은 빌드 {diff.count(0)}명. 어떤 특성인지는 로그에 이름이 없음)"))
    aug = sum(r["aug"] for _, r in refs)
    if m["aug"] or aug:
        print(f"주의: 증강 기원사가 내 전투에 {'있음' if m['aug'] else '없음'}, 비교한 {len(refs)}곳 중 {aug}곳에 있음. 있는 전투는 피해 일부가 기원사 몫으로 빠져 DPS와 피해 비중이 실제보다 낮게 나온다")
    print(f"표시: ▼ {len(refs)}명 모두보다 적음, ▲ 모두보다 많음. 표시가 없으면 차이로 말하지 않는다")
    print("\n== 전체 (나 | 비교 최소~최대, 중앙값)")
    for k in m["sum"]:
        v = [r["sum"].get(k, 0) for r in R]
        print(f"{spread(m['sum'][k], v)} {k}: {man(m['sum'][k])} | {man(min(v))}~{man(max(v))}, {man(statistics.median(v))}")
    label = {}
    for r in R + [m]:      # 내 로그의 이름(한국어)을 우선한다
        label.update({i: r["names"].get(i, "?") for i in r["casts"]})
        for k in ("buffs", "part"):
            label.update({i: n for i, (n, _) in r[k].items()})
    label.update({i: m["names"][i] for i in label if i in m["names"]})      # 내가 안 쓴 기술도 우리 로그에 이름이 있으면 그것을 쓴다
    own = set(m["names"]) | set(m["buffs"]) | set(m["part"])
    miss = sorted(i for i in label if i not in own and i > 0 and not re.search("[가-힣]", label[i]))
    for n in range(0, len(miss), 80):
        got = ranks("{gameData{%s}}" % " ".join(f"a{i}:ability(id:{i}){{name}}" for i in miss[n:n + 80]), None)["gameData"]
        label.update({i: got[f"a{i}"]["name"] for i in miss[n:n + 80] if got.get(f"a{i}") and got[f"a{i}"].get("name")})
    auto = automatic([r["when"] for r in R + [m]])
    main, pct1 = "HPS" if w["role"] == "힐러" else "DPS", lambda v: f"{v:.1f}%"
    dead = [f"| 💀 {go('죽은 뒤 남은 시간', m['at'] + '&type=deaths')} | **{clock(length - died)}** | 0:00 | 전투의 {100 * (length - died) / length:.0f}% |"] if died else []
    base = [line(main, lambda r: r["sum"][main], man, view, always=True)]
    if w["role"] == "힐러":
        k = "공대 힐 중 비중 %"
        base.append(line(k[:-2], lambda r: r["sum"].get(k, 0), pct1, view, always=True))
        for k, show, v2 in (("공대가 초당 받은 피해", man, "&type=damage-taken"), ("힐러 수", lambda v: f"{v:g}명", view)):
            mid = statistics.median(r["sum"].get(k, 0) for r in R)
            near = min(R, key=lambda r: abs(r["sum"].get(k, 0) - mid))
            v = m["sum"][k]
            gap = "같음" if v == mid else f"보통의 {100 * v / max(1, mid):.0f}%"
            base.append(f"| ⬜ {go(k, raid(m, v2))} | **{show(v)}** | {go(show(mid), raid(near, v2))} | {gap} |")
    gear = statistics.median([x["bracketData"] for x, _ in refs if x.get("bracketData")] or [w["ilvl"]])
    tier = [f"| ⬜ 템렙 | **{w['ilvl']:g}** | {gear:g} | {abs(gear - w['ilvl']):g} {'낮음' if w['ilvl'] < gear else '높음'} |"] if abs(gear - w["ilvl"]) >= 4 else []
    pics = dead + base + tier
    press = {label.get(i) for r in R + [m] for i in r["casts"]}      # 남이 걸어준 버프는 그림에 넣지 않는다
    where = {"손 놓은 시간 %": "&type=casts", "보스와 떨어진 시간 %": "&type=damage-done&ability=1", "캔슬한 캐스팅 %": "&type=casts", "자원 낭비 %": lambda r: "&type=resources" + (f"&spell={100 + r['res']}" if r["res"] else "")}
    bad = lambda k, always=False: line(k[:-2], lambda r: r["sum"].get(k, 0), pct1, where[k], more=True, always=always) if k in m["sum"] else None
    pics += [bad(k) for k in where if m["sum"].get(k, 0) >= 5]
    row_apart = any("보스와 떨어진" in (x or "") for x in pics)
    val = lambda r, k, i: (r[k].get(i, 0) if k == "casts" else r[k].get(i, ("", 0))[1])
    often = lambda i: line(label.get(i, "?") + "(분당)", lambda r: val(r, "casts", i), lambda x: f"{x:.1f}번", f"&type=casts&ability={i}")
    uptime = lambda i, **k: line(label.get(i, "?") + " 유지율", lambda r: val(r, "buffs", i), pct1, f"&type=auras&ability={i}", **k)
    for k, head, floor in (("casts", "분당 시전", .3), ("buffs", "버프 유지율 % (남이 걸어준 것도 섞임)", 8), ("part", "힐 비중 %" if w["role"] == "힐러" else "피해 비중 %", 2)):
        rows, shown = [], set()
        lack = [] if k == "casts" else lack
        for i in set(m[k]).union(*[r[k] for r in R]):
            v, me_v = [val(r, k, i) for r in R], val(m, k, i)
            gap = me_v - statistics.median(v)
            if abs(gap) >= floor and spread(me_v, v) != " ":
                rows.append((abs(gap), i, me_v, v))
        print(f"\n== {head}: 범위를 벗어난 것만, 차이 큰 순")
        for _, i, me_v, v in sorted(rows, key=lambda r: -r[0]):
            if label.get(i) in shown or len(shown) >= 12:
                continue
            shown.add(label.get(i))
            if k == "casts" and me_v < min(v) and len(lack) < 3 and i not in auto and statistics.median(v) >= 4:
                lack.append(i)
            if k == "casts" and i not in auto or k == "buffs" and label.get(i) in press:
                pics.append(often(i) if k == "casts" else uptime(i))
            print(f"{spread(me_v, v)} {label.get(i, '?')}({i}{', 자동 발동' if k == 'casts' and i in auto else ''}): {me_v:.1f} | {min(v):.1f}~{max(v):.1f}, {statistics.median(v):.1f}")
        if not shown:
            print("없음")
    hits = by_target(m, R, line) if w["role"] != "힐러" else []
    pics += [row for _, row in hits]
    by_time(m, R, label, lack)

    def cells(i=None, swing=False):
        """30초 칸 그림 하나와 링크. 뒤처진 곳이 없으면 빈 글자."""
        me_, refs_ = m, R
        if swing:
            me_, *refs_ = [{**r, "when": [(t, 1) for t in r["swing"]]} for r in [m] + R]
            view = "&type=damage-done&ability=1"
            pic = strip(me_, refs_, lambda x: True, "보스에게 붙어 평타를 친 횟수, 시간대별", view)
        else:
            view = "&type=casts" + (f"&ability={i}" if i else "")
            pic = strip(m, R, (lambda x: x == i) if i else (lambda x: x not in auto), f"{label.get(i, '?')} 쓴 횟수, 시간대별" if i else "기술을 쓴 횟수, 시간대별", view)
        if not pic:
            return ""
        typical = sorted(refs_, key=lambda r: sum(not i or x == i for _, x in r["when"]) / r["ms"])[len(refs_) // 2]
        pic, (a0, a1) = pic
        return f"\n{pic}\n\n🔗 가장 뒤처진 {clock(a0)}~{clock(a1)}만: [나]({m['at']}{view}{window(m['t0'], a0, a1)}) · [비교한 사람]({typical['at']}{view}{window(typical['t0'], a0, a1)})"
    def show_screen(rows, best):
        """표와 시간대별 자료를 화면으로 저장한다."""
        flat = lambda s: re.sub(r"\[([^]]*)\]\([^)]*\)", r"\1", s).replace("*", "").strip()
        data = [{**_raw[r], "odd": odd(r)} if r in _raw else (lambda c: {"name": c[1].lstrip("⬜💀 "), "me": c[2], "usual": c[3], "far": -1})([flat(x) for x in r.split("|")]) for r in rows]
        STEP, times = 30000, []

        def cut(name, pick, view, key="when"):
            count = lambda r, s, e: sum(s <= t < e and (key == "swing" or pick(i)) for t, i in (((t, 1) for t in r[key]) if key == "swing" else r[key]))
            cells = []
            for s in range(0, int(m["ms"]) - STEP // 2, STEP):
                e = min(s + STEP, m["ms"])
                rs = [count(r, s, e) for r in R if r["ms"] >= e]
                cells.append({"me": count(m, s, e), "refs": rs if len(rs) >= 3 else None})
            near = sorted(R, key=lambda r: count(r, 0, r["ms"]) / r["ms"])[len(R) // 2]
            times.append({"name": name, "cells": cells, "me": [m["at"] + view, m["t0"]], "ref": [near["at"] + view, near["t0"]]})
        if m["swing"]:
            cut("보스를 친 평타", None, "&type=damage-done&ability=1", "swing")
        for i in lack:
            cut(label.get(i, "?"), lambda x, i=i: x == i, f"&type=casts&ability={i}")
        cut("모든 기술", lambda x: x not in auto, "&type=casts")
        out = {"boss": f"{f['name']} {LEVEL[f['difficulty']]}" + (f" {pct:.0f}점" if pct is not None else ""), "no": p["fight"], "n": len(refs), "rows": data, "times": times, "lead": (first(best) or {}).get("name"),
               "who": f"같은 네임드를 잡은 같은 전문화 {len(refs)}명, 템렙 {min(x.get('bracketData') or 0 for x, _ in refs)}~{max(x.get('bracketData') or 0 for x, _ in refs)} ({w['name']} {w['ilvl']:g})" + (f" · {clock(died)}에 죽기 전까지만" if died else "")}
        if getattr(a, "board", None):
            screen("week", f"{name}-종합", {"me": name, **a.board, "compare": out})
        else:
            screen("compare", f"{p['code']}-{p['fight']}-비교", {"me": w["name"], "title": f"{nth(p)} 비교", "mark": nth(p), "meta": f"{clock(length)} · {'킬' if f['kill'] else '전멸'}", "foot": FOOT, **out})
    def odd(x):
        """한 번도 안 썼거나, 특성이 모두와 다를 때 거의 안 쓴 기술. 고르지 않은 특성이나 없는 장신구일 수 있다."""
        r = _raw.get(x) or {}
        if r and r["me"] == 0 and re.search("분당|유지율", r["name"]):      # 한 번도 안 쓴 것은 없는 기술이나 장신구일 수 있다
            return True
        return bool("(분당)" in r.get("name", "") and w["talents"] and diff and 0 not in diff and r["me"] < .2 * statistics.median(r["refs"]))

    def first(best):
        """가장 먼저 볼 것 하나. 답의 결론, 🎯, 화면 제목이 모두 이것이다. 기믹 때문일 수 있거나 결과일 뿐인 값은 다른 것이 없을 때만 고른다."""
        def gap(r):
            mid = statistics.median(r["refs"])
            return (r["me"] / mid if mid else 1 + r["me"]) if r["more"] else mid / r["me"] if r["me"] else 9
        rare = lambda r: "(분당)" in r["name"] and statistics.median(r["refs"]) < 1      # 한 전투에 몇 번 안 쓰는 기술은 한 번 차이로 크게 벌어진다
        near_ = lambda r: r["me"] > max(r["refs"]) and r["show"] != r["high"] if r["more"] else r["me"] < min(r["refs"]) and r["show"] != r["low"]      # 이미 누군가만큼 한 것은 목표로 삼을 값이 없다
        far = [_raw[x] for x in best if x in _raw and _raw[x]["far"] > 0 and not odd(x) and near_(_raw[x])]
        return max(far, key=lambda r: ("보스와 떨어진" not in r["name"] and not r["name"].startswith(main), not rare(r), gap(r)), default=None)

    def tell(rows, best):
        """간단한 결과. 벌어진 줄과, 단정하면 안 되는 까닭."""
        flat = lambda s: re.sub(r"\s*\|\s*", " | ", s.strip().strip("|").strip())
        def said_(x):
            r = _raw.get(x)
            if not r:      # 💀, ⬜ 줄
                c = [y.strip() for y in x.strip().strip("|").split("|")]
                return f"{c[0]}: {'' if '💀' in c[0] else '나 ' if '템렙' in c[0] else '우리 '}{c[1]}" + (f", 보통 {c[2]}" if "💀" not in c[0] else f" ({c[3]})")
            mark = {2: "🟥", 1: "🟨"}.get(r["far"], "🟩")
            return f"{mark} {go(r['name'], r['url'])}: 나 **{r['show']}**, 보통 {go(r['usual'], r['near'])}" + (" · 특성이나 장비 차이일 수 있음" if odd(x) else "")
        lv = [x.get("bracketData") or 0 for x, _ in refs]
        fixed = [x for x in rows if x not in _raw]
        print(proof(*[said_(x) for x in fixed if "💀" in x], *[said_(x) for x in best if x in _raw], *[said_(x) for x in fixed if "💀" not in x],
                   f"비교: {f['name']} {LEVEL[f['difficulty']]} {nth(p)}({clock(length)}, {'킬' if f['kill'] else '전멸'}), 잡은 같은 전문화 {len(refs)}명, 템렙 {min(lv)}~{max(lv)}(나 {w['ilvl']:g})" + (", 순위 상위 15~35%" if pct is not None else ", 순위표 앞쪽의 아주 잘하는 사람들")))
        rest, top = [_raw[x] for x in dict.fromkeys(base[:1] + rows) if x in _raw and x not in best], first(best)
        print(fact(f"{w['class']} {w['spec']}({side(w)})" + (f", 점수 {pct:.0f}점" if pct is not None else ""),
                   rest and "그 밖에: " + ", ".join(f"{r['name']} 나 {r['show']}/보통 {r['usual']}" for r in rest[:6]),
                   died and f"내가 {clock(died)}에 죽어, 모든 값은 그때까지만 센 것. 죽은 것과 덜 쓴 것을 나눠 말할 것",
                   rose and f"{rose}에 죽었다가 살아남. 그 직후에 빈 것은 죽어 있던 시간", late,
                   top and f"가장 먼저 볼 것: {top['name']}. 화면 제목도 이것이므로 결론에 넣고, 🎯 줄은 이대로 붙인다: 🎯 **다음 목표:** {f['name']}에서 {top['name']} {top['show']} → **{top['high'] if top['more'] else top['low']}** (비교한 사람 중 나와 가장 가까운 값)",
                   w["talents"] and diff and 0 not in diff and "특성이 비교한 사람 모두와 다름. 특성 때문에 달라질 값은 고칠 점으로 단정하지 말 것",
                   (m["aug"] or aug) and bool(m["aug"]) != (aug > len(refs) / 2) and "증강 기원사가 있고 없는 것이 달라 DPS 차이의 일부는 그 때문일 수 있음",
                   w["role"] == "탱커" and "탱커 점수는 딜만 본 것. 낮다고 탱킹을 못한 것이 아님",
                   w["role"] == "힐러" and "힐러의 힐량은 공대가 맞은 만큼만 나옴. ⬜ 조건을 먼저 말하고, 공대 힐 중 비중이 보통과 비슷하면 낮지 않다고 말할 것",
                   any("보스와 떨어진" in x for x in rows) and "보스와 떨어진 시간은 평타가 5초 넘게 끊긴 시간. 까닭은 로그에 없으니 기믹이나 이동이었는지 물을 것",
                   any("캔슬한 캐스팅" in x for x in rows) and "캔슬한 캐스팅은 시작하고 끝내지 못한 시전. 이동이나 기믹 때문일 수 있음"))
    if getattr(a, "week", None):      # 종합 분석은 역할마다 볼 것을 정해 두었다
        kind = side(w)
        apart, waste, broke = bad("보스와 떨어진 시간 %", True), bad("자원 낭비 %", kind != "원딜"), bad("캔슬한 캐스팅 %", True)
        lack.sort(key=lambda i: not often(i))      # 표에 나올 만큼 벌어진 기술부터
        lack.sort(key=lambda i: odd(often(i)))
        less = often(lack[0]) if lack else None
        weak = min((h for h in hits if h[1]), default=(0, None))[1]
        guard = GUARD.get((w["class"], w["spec"]))
        guard = uptime(guard, always=True) if guard in label else None
        if guard and getattr(a, "board", None):
            a.board["guard"] = _raw[guard]["name"]
        rows = {"탱커": [guard, apart, waste, less], "힐러": base[1:] + [less], "근딜": [base[0], apart, waste, less, weak], "원딜": [base[0], broke, waste, less, weak]}[kind]
        rows = [r for r in dead + rows + tier if r]
        tell(rows, rows)
        print(COPY)
        print(a.week)
        print(f"\n**{'가장 아쉬운 킬' if f['kill'] else '가장 오래 간 트라이'}: {f['name']} {LEVEL[f['difficulty']]}** ({kind}, {clock(length)}{f', {pct:.0f}점' if pct is not None else ''})\n")
        print(table("항목", "나", "보통", "보통을 100%로 봤을 때") + "\n" + "\n".join(rows))
        print("\n🟩 비슷 · 🟨 조금 벌어짐 · 🟥 크게 벌어짐" + (" · ⬜ 내가 바꿀 수 없는 조건" if any("⬜" in r for r in rows) else ""))
        print("\n" + TAP)
        print((cells(swing=True) if m["swing"] else "") or (cells(lack[0]) if lack else "") or cells() or "\n시간대별로는 뒤처진 구간이 없음")
        show_screen(rows, rows)
        return
    print(COPY)
    print("표는 아래 줄에서 결론의 근거가 되는 3~5줄만 고른다.\n")
    print(table("항목", "나", "보통", "보통을 100%로 봤을 때"))
    print("\n".join(filter(None, pics)))
    if w["role"] == "힐러":
        print("\n🟩 비슷 · 🟨 조금 벌어짐 · 🟥 크게 벌어짐 · ⬜ 내가 바꿀 수 없는 조건")
    print("\n" + TAP)
    best = sorted((x for x in pics if x and _raw.get(x, {}).get("far", 0) > 0), key=lambda x: (odd(x), -_raw[x]["far"]))[:4]
    tell([x for x in pics if x], best)
    shown = 0
    if row_apart:
        print(cells(swing=True))
        shown = 1
    for i in lack + [None]:
        pic = cells(i)
        if pic:
            print(pic)
            shown += 1
    if not shown:
        print("\n시간대별로는 뒤처진 구간이 없음")
    show_screen([x for x in pics if x], best)


def by_time(m, R, label, lack):
    """30초마다 시전 수와 자원 낭비를 비교한다. 어느 구간에서 뒤처졌는지, 남들도 그때 쉬었는지 본다."""
    STEP = 30000
    print("\n== 시간대별: 비교한 사람 모두보다 적게 쓴 구간만 (30초 단위, 나 | 비교 최소~최대, 중앙값)")
    rows = []
    for s in range(0, int(m["ms"]), STEP):
        e = min(s + STEP, m["ms"])
        rs = [r for r in R if r["ms"] >= e]
        if e - s < STEP / 2 or len(rs) < 3:
            continue
        cut = lambda r: collections.Counter(i for t, i in r["when"] if s <= t < e)
        mc, rc = cut(m), [cut(r) for r in rs]
        v = [sum(c.values()) for c in rc]
        if sum(mc.values()) >= min(v):
            continue
        less = sorted(((statistics.median(c[i] for c in rc) - mc[i], i) for i in set().union(*rc) if mc[i] < min(c[i] for c in rc)), reverse=True)
        names, few = set(), []
        for _, i in less:
            if label.get(i, "?") not in names and len(few) < 3:
                names.add(label.get(i, "?"))
                few.append(f"{label.get(i, '?')}({i}) {mc[i]} | {min(c[i] for c in rc)}~{max(c[i] for c in rc)}")
        waste = lambda r: (lambda x: 100 * sum(w for _, w in x) / max(1, sum(g for g, _ in x)))([(g, w) for t, g, w in r["flow"] if s <= t < e])
        w = [waste(r) for r in rs]
        rows.append((statistics.median(v) - sum(mc.values()), f"{clock(s)}~{clock(e)} 시전 {sum(mc.values())} | {min(v)}~{max(v)}, {statistics.median(v):g}"
                     + (f" · 자원 낭비 {waste(m):.0f}% | {min(w):.0f}~{max(w):.0f}, {statistics.median(w):.0f}%" if m["flow"] else "") + (" · 덜 쓴 것: " + "; ".join(few) if few else ""), s))
    top = sorted(sorted(rows, reverse=True)[:6], key=lambda r: r[2])
    print("\n".join(r[1] for r in top) or "없음")
    if len(rows) > len(top):
        print(f"(모두 {len(rows)}구간 중 차이가 큰 6구간만 적음)")
    for i in lack:
        cells = []
        for s in range(0, int(m["ms"]) - STEP // 2, STEP):
            rs = [r for r in R if r["ms"] >= min(s + STEP, m["ms"])]
            n = lambda r: sum(k == i and s <= t < min(s + STEP, m["ms"]) for t, k in r["when"])
            if len(rs) >= 3:
                cells.append(f"{clock(s)} {n(m)}({statistics.median(map(n, rs)):g})")
        print(f"{label.get(i, '?')}({i})를 30초마다 쓴 횟수, 괄호는 비교 중앙값:", " · ".join(cells))
    ts = sorted(t for t, _ in m["when"])
    gaps = sorted(((b - a, a) for a, b in zip(ts, ts[1:]) if b - a >= 5000), reverse=True)[:4]
    if gaps:
        print("내가 5초 넘게 아무것도 안 쓴 곳:", "; ".join(
            f"{clock(a)}부터 {g / 1000:.0f}초(비교한 사람은 같은 때 시전 " + "~".join(str(f([sum(a < t < a + g for t, _ in r['when']) for r in R if r['ms'] >= a + g] or [0])) for f in (min, max)) + "번)"
            for g, a in sorted(gaps, key=lambda x: x[1])))
    print("기믹 시각은 공대마다 몇 초씩 어긋날 수 있다")


def by_target(m, R, line):
    print("\n== 대상별 DPS (나 | 비교 최소~최대, 중앙값). 직접 친 것과 함께 맞은 것이 섞여 있음")
    name = {i: n for r in R + [m] for i, (n, _) in r["on"].items()}
    val = lambda r, i: r["on"].get(i, ("", 0))[1]
    rows = [(statistics.median(val(r, i) for r in R), i) for i in name]
    floor, pics = .02 * max(1, m["sum"]["DPS"]), []
    for mid, i in sorted(rows, reverse=True)[:6]:
        v = [val(r, i) for r in R]
        if max(mid, val(m, i)) >= floor:
            print(f"{spread(val(m, i), v)} {name[i]}: {man(val(m, i))} | {man(min(v))}~{man(max(v))}, {man(mid)}")
            if val(m, i) > .9 * m["sum"]["DPS"] and mid > .9 * statistics.median(r["sum"]["DPS"] for r in R):
                continue      # 적이 하나뿐이면 DPS와 같은 줄이 된다
            pics.append((val(m, i) / max(1, mid), line(f"{name[i]}에게 넣은 DPS", lambda r: val(r, i), man, lambda r: "&type=damage-done" + (f"&target={r['npc'][i]}" if i in r["npc"] else ""))))
    return pics


def raid_only(p):
    if p["f"]["difficulty"] not in (3, 4, 5):
        raise Stop("비교는 공격대 일반, 영웅, 신화만 됨. 쐐기와 공찾은 fights와 death만 쓸 수 있음")


def mechanic(p, ids, begin, length, me=False):
    """begin(ms)부터 length(ms)까지 그 기술이 공대에 한 일. me(없으면 None)를 주면 사람마다 맞은 횟수도 돌려준다."""
    f, t0 = p["f"], p["f"]["startTime"]
    t1, who = min(f["endTime"], t0 + length), p["who"]
    own, each, up = collections.Counter(), collections.Counter(), {}
    out = {"직접 맞은 횟수": 0, "맞은 뒤 이어진 지속 피해 횟수": 0, "맞은 사람": set(), "디버프 걸림": 0, "가장 높은 중첩": 0, "해제": 0, "차단": 0, "이 기술로 사망": 0}
    some = ",".join(map(str, ids))
    find = json.dumps(f'ability.id in ({some}) or type in ("death","dispel","interrupt")')      # 해제와 차단은 대상 기술로 거를 수 없어 모두 받는다
    for x in events(p["code"], p["fight"], f"dataType:All,filterExpression:{find}", t0 + begin, t1):
        i, on = x.get("abilityGameID"), x.get("targetID")
        if x["type"] == "damage" and i in ids and on in who:
            kind = "맞은 뒤 이어진 지속 피해 횟수" if x.get("tick") else "직접 맞은 횟수"
            out[kind] += 1
            own[kind] += on == me
            each[on] += not x.get("tick")
            own[i] += 1
            out["맞은 사람"].add(on)
        elif x["type"] in ("applydebuff", "applydebuffstack") and i in ids and on in who:
            out["디버프 걸림"] += x["type"] == "applydebuff"
            out["가장 높은 중첩"] = max(out["가장 높은 중첩"], x.get("stack", 1))
            up.setdefault(x.get("stack", 1), clock(x["timestamp"] - t0))
        elif x["type"] in ("dispel", "interrupt") and x.get("extraAbilityGameID") in ids:
            out["해제" if x["type"] == "dispel" else "차단"] += 1
        elif x["type"] == "death" and on in who and x.get("killingAbilityGameID") in ids:
            out["이 기술로 사망"] += 1
    out["맞은 사람"] = len(out["맞은 사람"])
    return out if me is False else (out, own, each, up)


def cmd_mechanic(a):
    try:
        ids = [int(x) for x in a.id.split(",")]
    except ValueError:
        raise Stop("--id에는 기술 번호를 쉼표로 이어 적으세요. 번호는 fights와 death 결과의 괄호 안에 있음")
    p = load(code_of(a.code), a.fight)
    raid_only(p)
    said([p], f"{', '.join(sorted({p['names'][i] for i in ids if i in p['names']})) or '기술'}, 잡은 공대와 비교", [c["name"] for c in characters()])
    # 피해와 디버프는 이름이 같아도 번호가 다르다. 같은 이름의 번호를 모두 본다
    same = {p["names"].get(i) for i in ids} - {None}
    ids = sorted(set(ids) | {i for i, n in p["names"].items() if n in same})
    f = p["f"]
    length = f["endTime"] - f["startTime"]
    try:
        when = lambda t: (int(t.split(":")[0]) * 60 + int(t.split(":")[1])) * 1000
        begin, length = when(a.start) if a.start else 0, min(length, when(a.to)) if a.to else length
    except (ValueError, IndexError):
        raise Stop("시각은 4:30처럼 적으세요")
    if begin >= length:
        raise Stop("--from이 전투가 끝난 시각이나 --to보다 늦음")
    rows = ranks("""query($i:Int!,$d:Int){worldData{encounter(id:$i){fightRankings(difficulty:$d,metric:speed,page:2)}}}""",
               {"i": f["encounterID"], "d": f["difficulty"]})["worldData"]["encounter"]["fightRankings"].get("rankings") or []
    if len(rows) < REFS:      # 시즌 초반에는 둘째 쪽이 비어 있다
        rows += ranks("""query($i:Int!,$d:Int){worldData{encounter(id:$i){fightRankings(difficulty:$d,metric:speed,page:1)}}}""",
                    {"i": f["encounterID"], "d": f["difficulty"]})["worldData"]["encounter"]["fightRankings"].get("rankings") or []
    rows = [x for x in rows if x.get("report") and not x["report"]["code"].startswith("a:") and x["report"]["code"] != p["code"]]
    # 우리가 오래 싸웠으면 더 긴 킬이 없다. 비교할 공대가 있는 데까지만 잘라서 본다
    longest = sorted((x["duration"] for x in rows), reverse=True)[:2 * REFS]
    if longest and longest[-1] < length:
        length = longest[-1]
        if begin >= length:
            raise Stop(f"잡은 공대는 대부분 {clock(length)} 전에 끝나서 그 뒤는 비교할 수 없음")
    rows = [x for x in rows if x["duration"] >= length]
    # 앞에서 다섯이 아니라 고르게 뽑는다
    rows = [rows[int(i * len(rows) / min(len(rows), 2 * REFS))] for i in range(min(len(rows), 2 * REFS))]
    refs, links = [], []
    for x in rows:
        if len(refs) == REFS:
            break
        try:
            q = load(x["report"]["code"], x["report"]["fightID"])
            refs.append(mechanic(q, ids, begin, length))
            links.append((link(q["code"], q["fight"]), window(q["f"]["startTime"], begin, length)))
        except Stop as e:
            if "한도" in str(e):
                raise
    if len(refs) < 3:
        raise Stop(f"비교할 공대가 {len(refs)}곳뿐이라 비교하지 않음")
    myself = mine(p, [c["name"] for c in characters(a.char)], False)
    m, own, each, up = mechanic(p, ids, begin, length, myself)
    print(title(p))
    print("기술:", ", ".join(f"{p['names'].get(i, '이 로그에 없음')}({i})" for i in ids))
    print(f"잡은 공대 {len(refs)}곳과 {clock(begin)}부터 {clock(length)}까지 비교 (공대 전체. 우리 | 최소~최대, 중앙값). ▼▲가 없으면 차이로 말하지 않는다")
    for k in m:
        v = [r[k] for r in refs]
        print(f"{spread(m[k], v)} {k}: {m[k]} | {min(v)}~{max(v)}, {statistics.median(v):g}")
    if len(up) > 1:
        print("우리 중첩이 오른 때(공대에서 가장 먼저 그 중첩이 된 사람 기준): " + " → ".join(f"{k}중첩 {t}" for k, t in sorted(up.items())[:12]))
    print("비교한 로그:", " ".join(u for u, _ in links))
    skills = ", ".join(sorted({p["names"][i] for i in ids if i in p["names"]}))
    print("이 전투에 내 캐릭터는 없음. 공대만 비교함" if myself is None else "그중 나(우리 공대 한 사람 평균):", ", ".join(f"{k} {own[k]}번({m[k] / len(p['who']):.1f}번)" for k in ("직접 맞은 횟수", "맞은 뒤 이어진 지속 피해 횟수") if myself is not None))
    times = lambda v: f"{v:g}번"
    hit = max(ids, key=lambda i: own[i])
    took, stuck = f"&type=damage-taken&ability={hit}", f"&type=auras&spells=debuffs&ability={ids[0]}"
    ours = (link(p["code"], p["fight"]), window(f["startTime"], begin, length))
    row = lambda k, show, v, more, name=None: versus(name or k, m[k], [r[k] for r in refs], show, more=more, url=v.join(ours), urls=[v.join(x) for x in links])
    pics = [row("직접 맞은 횟수", times, took, True, "맞은 횟수"), row("맞은 사람", lambda v: f"{v:g}명", took, True), row("가장 높은 중첩", lambda v: f"{v:g}중첩", stuck, True),
            row("이 기술로 사망", times, "&type=deaths", True), row("해제", times, "&type=dispels", False), row("차단", times, "&type=interrupts", False)]
    if not any(pics):
        print(fact(f"{skills}: 맞은 횟수, 중첩, 사망, 해제 모두 잡은 공대와 비슷함. 이 기술은 차이가 아님"))
    if any(pics):
        rows = [_raw[x] for x in pics if x]
        print(proof(*[f"{skills} {go(r['name'], r['url'])}: 우리 **{r['show']}**, 잡은 공대 보통 {go(r['usual'], r['near'])}" for r in rows if r["far"] > 0][:3],
                   f"나는 {own['직접 맞은 횟수']}번 맞음(우리 한 사람 평균 {m['직접 맞은 횟수'] / len(p['who']):.1f}번)" if m["직접 맞은 횟수"] and myself is not None else "",
                   f"비교: {f['name']} {LEVEL.get(f['difficulty'], '')} {nth(p)}의 {clock(begin)}~{clock(length)}, 잡은 공대 {len(refs)}곳의 같은 시간대"))
        print(fact(f"{skills}: 우리 공대 전체와 잡은 공대 비교. 비슷한 것: " + (", ".join(f"{k} {m[k]}/{statistics.median(r[k] for r in refs):g}" for k in m if spread(m[k], [r[k] for r in refs]) == " ") or "없음")))
        screen("compare", f"{p['code']}-{p['fight']}-기술", {"me": p["who"][myself]["name"] if myself in p["who"] else None, "view": "raid", "mark": nth(p), "cls": {w["name"]: w["class"] for w in p["who"].values()}, "title": f"{nth(p)}, 잡은 공대와 비교", "skill": ', '.join(sorted({p['names'][i] for i in ids if i in p['names']})), "boss": f"{f['name']} {LEVEL.get(f['difficulty'], '')}",
               "no": p["fight"], "meta": f"{clock(begin)}~{clock(length)}", "n": len(refs), "rows": rows, "times": [], "each": [[side(p["who"][i]), p["who"][i]["name"], i == myself, each[i], f"{ours[0]}&source={i}{took}{ours[1]}"] for i in sorted(p["who"], key=lambda i: -each[i])], "who": f"같은 네임드를 잡은 공대 {len(refs)}곳의 같은 시간대({clock(begin)}~{clock(length)})입니다. 숫자는 모두 공대 전체를 더한 것입니다.",
               "foot": "잡은 공대는 빠른 킬 순위에서 고르게 골랐습니다. 맞은 뒤 이어지는 지속 피해는 맞은 횟수에 넣지 않았습니다."})
        print(COPY + "\n")
        print(table("항목 (공대 전체)", "우리", "잡은 공대 보통", "잡은 공대와 비교"))
        print("\n".join(filter(None, pics)))
        print(f"\n항목을 누르면 우리 기록, 보통 값을 누르면 잡은 공대의 기록이 열려요({clock(begin)}~{clock(length)}만).")


# ---------- 전장 재생 ----------

def picture(data):
    """게임 그림(BLP2, DXT)을 푼다. (너비, 높이, 줄마다 RGB)"""
    kind, _, style, _, w, h = struct.unpack_from("<BBBBII", data, 8)
    at = struct.unpack_from("<I", data, 20)[0]
    if data[:4] != b"BLP2" or kind != 2:
        raise ValueError("모르는 그림 형식")
    size, skip = (8, 0) if style == 0 else (16, 8)
    rows = [bytearray(w * 3) for _ in range(h)]
    for by in range(0, h, 4):
        for bx in range(0, w, 4):
            c0, c1, bits = struct.unpack_from("<HHI", data, at + skip)
            at += size
            a, b = (((c >> 11) * 255 // 31, (c >> 5 & 63) * 255 // 63, (c & 31) * 255 // 31) for c in (c0, c1))
            mix = lambda m, n, d: bytes((x * m + y * n) // d for x, y in zip(a, b))
            pal = (bytes(a), bytes(b), mix(2, 1, 3), mix(1, 2, 3)) if c0 > c1 or skip else (bytes(a), bytes(b), mix(1, 1, 2), b"\0\0\0")
            for y in range(4):
                rows[by + y][bx * 3:bx * 3 + 12] = b"".join(pal[bits >> 2 * (y * 4 + x) & 3] for x in range(4))
    return w, h, rows


def ground(number, box):
    """전장 배경. 게임의 공식 지도 조각에서 싸운 곳만 잘라 로그 좌표(0.1야드)에 맞춘다. 한 번 만들면 저장해 다시 쓴다. 못 받으면 배경 없이 그린다."""
    path = os.path.join(MY, "cache", f"map-{number}-{'_'.join(map(str, box))}.json")
    had = recall(path)
    if had:
        return had

    def get(at):
        with urllib.request.urlopen(urllib.request.Request("https://wago.tools" + at, headers={"User-Agent": "wow-log-kit"}), timeout=15) as r:
            return r.read()

    def rows(name, key, value):
        return [r for r in csv.DictReader(io.StringIO(get(f"/db2/{name}/csv?product=wow&filter[{key}]=exact:{value}").decode("utf-8-sig"))) if r[key] == str(value)]
    try:
        spot = min((r for r in rows("UiMapAssignment", "UiMapID", number) if float(r["Region_3"]) > float(r["Region_0"])), key=lambda r: int(r["OrderIndex"]))
        art = min(rows("UiMapXMapArt", "UiMapID", number), key=lambda r: int(r["PhaseID"]))["UiMapArtID"]
        with ThreadPoolExecutor(3) as t:
            tiles, style = t.map(lambda q: rows(*q), (("UiMapArtTile", "UiMapArtID", art), ("UiMapArt", "ID", art)))
        layer = next(r for r in rows("UiMapArtStyleLayer", "UiMapArtStyleID", style[0]["UiMapArtStyleID"]) if r["LayerIndex"] == "0")
        W, H, tw, th = (int(layer[k]) for k in ("LayerWidth", "LayerHeight", "TileWidth", "TileHeight"))
        # 게임은 북쪽이 +X, 서쪽이 +Y이고 로그는 동쪽이 +x, 북쪽이 +y다
        x0, y0, x1, y1 = (float(spot[f"Region_{i}"]) for i in (0, 1, 3, 4))
        u0, v0, u1, v1 = (float(spot[k]) for k in ("UiMin_0", "UiMin_1", "UiMax_0", "UiMax_1"))
        w, h = (y1 - y0) / (u1 - u0), (x1 - x0) / (v1 - v0)
        left, top, k = -y1 - u0 * w, x1 + v0 * h, W / w
        a, b, c, d = (max(0, int((box[0] / 10 - left) * k)), max(0, int((top - box[3] / 10) * k)), min(W, int((box[1] / 10 - left) * k) + 1), min(H, int((top - box[2] / 10) * k) + 1))
        if c - a < 8 or d - b < 8:
            return None
        need = [t for t in tiles if t["LayerIndex"] == "0" and int(t["ColIndex"]) * tw < c and (int(t["ColIndex"]) + 1) * tw > a and int(t["RowIndex"]) * th < d and (int(t["RowIndex"]) + 1) * th > b]
        with ThreadPoolExecutor(4) as t:
            blobs = list(t.map(lambda q: get(f"/api/casc/{q['FileDataID']}"), need))
        out = [bytearray((c - a) * 3) for _ in range(d - b)]
        for t, blob in zip(need, blobs):
            ox, oy = int(t["ColIndex"]) * tw, int(t["RowIndex"]) * th
            pw, ph, px = picture(blob)
            s, e = max(a, ox), min(c, ox + pw)
            for y in range(max(b, oy), min(d, oy + ph)):
                out[y - b][(s - a) * 3:(e - a) * 3] = px[y - oy][(s - ox) * 3:(e - ox) * 3]
        chunk = lambda n, v: struct.pack(">I", len(v)) + n + v + struct.pack(">I", zlib.crc32(n + v))
        png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", c - a, d - b, 8, 2, 0, 0, 0)) + chunk(b"IDAT", zlib.compress(b"".join(b"\0" + bytes(r) for r in out), 9)) + chunk(b"IEND", b"")
        got = {"src": "data:image/png;base64," + base64.b64encode(png).decode(), "left": round((left + a / k) * 10), "right": round((left + c / k) * 10), "top": round((top - b / k) * 10), "bottom": round((top - d / k) * 10)}
    except (OSError, ValueError, KeyError, StopIteration, IndexError, struct.error, ZeroDivisionError):
        return None
    note(path, **got)
    return got


def cast_log(p):
    """전투 전체에서 공대원이 쓴 기술. 쓴 사람의 자리와 체력이 함께 온다. 전투 하나에 2점쯤 든다."""
    return [x for x in events(p["code"], p["fight"], "dataType:Casts,includeResources:true", p["f"]["startTime"], p["f"]["endTime"]) if x["type"] == "cast" and x.get("sourceID") in p["who"]]


def aims(p, casts):
    """공대원이 기술을 쓸 때 고른 대상. 딜러는 적, 힐러는 아군만 본다. 대상 없이 쓰는 기술(장판, 광역)은 빠진다."""
    out, t0 = collections.defaultdict(list), p["f"]["startTime"]
    for x in casts:
        i, on = x["sourceID"], x.get("targetID")
        if not on or on == i:
            continue
        heal, foe = p["who"][i]["role"] == "힐러", p["actors"].get(on, {})
        if (on in p["who"]) if heal else (foe.get("type") in ("NPC", "Boss") and foe.get("name") != "Environment" and on not in p["who"]):
            out[i].append((x["timestamp"] - t0, on, x.get("targetInstance", 1)))
    return out


def targets(p, ds, me, aim):
    """전투 전체: 15초마다 딜러 몇 명이 어느 적을 쳤나, 힐러마다 누구를 골라 살렸나."""
    f, t0, STEP = p["f"], p["f"]["startTime"], 15000
    name, down = lambda i: p["actors"][i]["name"], {}
    for x in ds:
        down[x["targetID"]] = x["timestamp"] - t0
    dps = [i for i, w in p["who"].items() if w["role"] == "딜러"]
    foes = [n for n, _ in collections.Counter(name(on) for i in dps for _, on, _ in aim[i]).most_common()]
    rows = []
    for i in dps:
        at = []
        for s in range(0, f["endTime"] - t0, STEP):
            hit = collections.Counter(name(on) for t, on, _ in aim[i] if s <= t < s + STEP)
            at.append(foes.index(hit.most_common(1)[0][0]) if hit else -2 if down.get(i, 9e9) <= s + STEP else -1)
        rows.append([side(p["who"][i]), p["who"][i]["name"], i == me, at])
    heal = []
    for i, w in p["who"].items():
        if w["role"] == "힐러":
            got = collections.Counter(on for _, on, _ in aim[i])
            heal.append([side(w), w["name"], i == me, [[side(p["who"][on]), p["who"][on]["name"], on == me, n] for on, n in got.most_common()], i])
    return {"step": STEP // 1000, "foes": foes, "dps": rows, "heal": heal}


def at_work(got, mid):
    """그 시각(ms)에 딜 타겟과 힐 타겟을 글로 돌려준다."""
    out = []
    k = min(int(mid / 1000 // got["step"]), max(len(r[3]) for r in got["dps"]) - 1) if got["dps"] else 0
    hit = collections.Counter(r[3][k] for r in got["dps"])
    out.append(f"{clock(k * got['step'] * 1000)}~{clock((k + 1) * got['step'] * 1000)}의 딜 타겟(시전할 때 고른 적): "
          + (", ".join(f"{got['foes'][i]} {n}명" for i, n in hit.most_common() if i >= 0) or "없음") + (f", 고른 대상 없음 {hit[-1]}명" if hit[-1] else "") + (f", 죽음 {hit[-2]}명" if hit[-2] else ""))
    for role, _, my, to, _ in got["heal"]:
        by, n = collections.Counter(), sum(x[3] for x in to)
        for r, _, _, c in to:
            by[r] += c
        out.append(f"힐러{'(나)' if my else ''}의 힐 타겟(전투 전체, 대상을 고르는 힐 {n}번): " + ", ".join(f"{r} {100 * c / n:.0f}%" for r, c in by.most_common()))
    return "\n".join(out)


def moves(p, ds, me, mid, aim, casts):
    """전투 전체의 움직임. 사람마다 자리, 체력, 맞은 기술, 쓴 기술, 중첩, 고른 대상을 담는다. mid(전투 시작부터 ms)는 처음 보여줄 때. 8점쯤 든다."""
    f, t0 = p["f"], p["f"]["startTime"]
    get = lambda q: events(p["code"], p["fight"], q, t0, f["endTime"])
    with ThreadPoolExecutor(3) as t:      # 적의 자리는 1초에 한 번만 골라 받는다. 모두 받으면 서너 배가 든다
        hurt, seen, stuck = t.map(get, ("dataType:DamageTaken,includeResources:true", 'dataType:DamageDone,includeResources:true,filterExpression:"timestamp % 1000 < 60"', "dataType:Debuffs"))
    where, foes, last, names = collections.defaultdict(list), collections.defaultdict(list), {}, {}
    sec = lambda x: (x["timestamp"] - t0) // 100 / 10      # 글의 시각과 어긋나지 않게 버린다
    call = lambda i: names.setdefault(p["names"].get(i, "알 수 없음"), len(names))
    for x in sorted(casts + hurt + seen, key=lambda x: x["timestamp"]):
        if x.get("x") is None:
            continue
        own = x.get("resourceActor") == 1
        i, n = x.get("sourceID" if own else "targetID"), x.get("sourceInstance" if own else "targetInstance", 1)
        kind = "who" if i in p["who"] else "foe" if p["actors"].get(i, {}).get("type") in ("NPC", "Boss") and not p["actors"][i].get("petOwner") else None
        if not kind or x["timestamp"] - last.get((i, n), -9e9) < 450:      # 0.5초마다 한 점이면 부드럽다
            continue
        last[i, n] = x["timestamp"]
        (where[i] if kind == "who" else foes[i, n]).append([sec(x), round(x["x"] / 10), round(x["y"] / 10), round(100 * x.get("hitPoints", 0) / (x.get("maxHitPoints") or 1))])
    if not where:
        return None
    xs, ys = (sorted(v[i] for r in where.values() for v in r) for i in (1, 2))
    cut = lambda v, q: v[int((len(v) - 1) * q)]
    box = [cut(xs, .01) - 150, cut(xs, .99) + 150, cut(ys, .01) - 150, cut(ys, .99) + 150]
    wide = max(0, ((box[3] - box[2]) * 2 - (box[1] - box[0])) / 2)      # 화면이 옆으로 넓으므로 배경은 양옆을 더 넉넉히 받는다
    maps = report(p["code"], "fights(fightIDs:$f){maps{id}}", f=[p["fight"]])["fights"][0]["maps"] or []
    kept_, order = [k for k, r in foes.items() if len(r) > 1], list(where)
    foe = [{"name": p["actors"][i]["name"], "boss": p["actors"][i].get("subType") == "Boss", "pts": foes[i, n]} for i, n in kept_]
    spot = {k: n for n, k in enumerate(kept_)}
    aimed = lambda i: [[round(t / 1000, 1), (order.index(on) if on in order else -1) if p["who"][i]["role"] == "힐러" else spot.get((on, n), -1)] + ([] if p["who"][i]["role"] == "힐러" else [p["actors"][on]["name"]]) for t, on, n in aim[i]]
    # 맞은 기술: 0.5초 안의 같은 기술은 합치고, 최대 체력의 4%보다 약한 것은 뺀다
    hits, full = collections.defaultdict(dict), collections.Counter()
    for x in hurt:
        i, v = x.get("targetID"), x.get("amount", 0) + x.get("absorbed", 0)
        if x["type"] == "damage" and i in where and v:
            if x.get("resourceActor") == 2:
                full[i] = max(full[i], x.get("maxHitPoints", 0))
            k = ((x["timestamp"] - t0) // 500, x["abilityGameID"])
            hits[i][k] = hits[i].get(k, 0) + v
    # 적이 맞힌 기술: 0.5초 안의 같은 기술은 합치고 몇 명이 맞았는지 센다. 이름이 같은 보이지 않는 적이 쓴 것은 보스의 것으로 본다
    did, lord = collections.defaultdict(lambda: collections.defaultdict(set)), {foe[n]["name"]: n for n in reversed(range(len(foe))) if foe[n]["boss"]}
    for x in hurt:
        n = spot.get((x.get("sourceID"), x.get("sourceInstance", 1)), lord.get(p["actors"].get(x.get("sourceID"), {}).get("name")))
        if n is not None and x["type"] == "damage" and not x.get("tick") and x.get("targetID") in where:
            did[n][(x["timestamp"] - t0) // 500, x["abilityGameID"]].add(order.index(x["targetID"]))
    for n, v in did.items():
        foe[n]["did"] = [[k / 2, call(a), len(w), next(iter(w)) if len(w) == 1 else -1] for (k, a), w in sorted(v.items())]
    runs = collections.defaultdict(set)
    for x in casts:
        if x.get("abilityGameID") not in (None, 1):
            runs[x["sourceID"]].add((x["timestamp"], x["abilityGameID"]))
    auto = {i: automatic([sorted(v)]) for i, v in runs.items()}
    piles = collections.defaultdict(list)
    for x in stuck:
        if x.get("targetID") in where and x["type"] in ("applydebuffstack", "removedebuffstack", "removedebuff") and x.get("sourceID") not in p["who"]:
            piles[x["targetID"]].append([sec(x), call(x["abilityGameID"]), 0 if x["type"] == "removedebuff" else x.get("stack", 1)])
    part = {"탱커": "tank", "힐러": "healer", "근딜": "mdps", "원딜": "rdps"}
    units = []
    for i, r in where.items():
        many = {n for _, n, c in piles[i] if c > 1}      # 한 번도 쌓이지 않은 디버프는 뺀다
        units.append({"role": part[side(p["who"][i])], "job": side(p["who"][i]), "name": p["who"][i]["name"], "me": i == me, "aim": aimed(i), "pts": r, "falls": [sec(x) for x in ds if x["targetID"] == i],
                      "hits": [[k / 2, call(a), round(100 * v / full[i])] for (k, a), v in sorted(hits[i].items()) if full[i] and v >= .04 * full[i]],
                      "cast": [[round((t - t0) / 1000, 1), call(a)] for t, a in sorted(runs[i]) if a not in auto[i]], "pile": [x for x in piles[i] if x[1] in many]})
    nicked(units, {w["name"]: w["class"] for w in p["who"].values()})
    return {"from": 0, "to": (f["endTime"] - t0) / 1000, "at": mid / 1000, "box": box, "foes": foe, "names": list(names), "units": units,
            "map": ground(maps[0]["id"], [round(v / 50) * 50 for v in (box[0] - wide, box[1] + wide, box[2] - 100, box[3] + 100)]) if maps else None}


def boss_id(say):
    """공부할 네임드 이름으로 (번호, 이름, 난이도, 공격대)를 찾는다. 가장 최근 공격대부터 본다."""
    level = next((k for k, v in LEVEL.items() if v in say and k != 10), None)
    boss = say.replace(LEVEL.get(level, "\0"), "").replace(" ", "")
    if not boss:
        raise Stop("네임드 이름을 적으세요. 예: study \"울라텍\"")
    zones = [z for x in ranks("query{worldData{expansions{id zones{id name difficulties{id} encounters{id name}}}}}", {})["worldData"]["expansions"] for z in x["zones"]]
    zones = [z for z in zones if any(d["id"] == 5 for d in z["difficulties"] or []) and not re.search("PTR|Beta|Complete", z["name"])]
    for z in sorted(zones, key=lambda z: -z["id"]):
        got = [e for e in z["encounters"] if boss in e["name"].replace(" ", "")]
        if got:
            return got[0]["id"], got[0]["name"], level or 5, z["name"]
    now = next((z for z in sorted(zones, key=lambda z: -z["id"]) if sum(bool(e["name"]) for e in z["encounters"]) > 3 and re.search("[가-힣]", z["encounters"][0]["name"])), None)
    raise Stop(f"'{say}'라는 네임드를 찾지 못함." + (f" {now['name']}의 네임드: {', '.join(e['name'] for e in now['encounters'])}" if now else ""))


def kills(number, level, need=REFS):
    """그 네임드를 잡은 공대의 킬. 기술 이름이 한국어로 나오게 한국 공대부터 고르고, 빠른 쪽에 몰리지 않게 고르게 뽑는다."""
    rows = []
    for region in ("kr", None):
        got = ranks("query($i:Int!,$d:Int,$r:String){worldData{encounter(id:$i){fightRankings(difficulty:$d,metric:speed,serverRegion:$r)}}}",
                    {"i": number, "d": level, "r": region})["worldData"]["encounter"]["fightRankings"].get("rankings") or []
        got = [x for x in got if x.get("report") and not x["report"]["code"].startswith("a:")]
        n = min(len(got), 2 * (need - len(rows)))
        rows += [(got[int(i * len(got) / n)], region == "kr") for i in range(n)]
        if len(rows) >= need:
            break
    return rows


def pace(code, fight, only=None):
    """전투 하나에서 적이 쓴 기술, 공대가 돌린 생존기, 공대가 받은 피해의 흐름."""
    p = load(code, fight)
    f, t0, t1, who = p["f"], p["f"]["startTime"], p["f"]["endTime"], p["who"]
    ids = ",".join(map(str, sorted(SHARED | HEALCD | GIVEN | TAUNT | LUST)))
    used, find = [], json.dumps(f'type="cast" and ability.id in ({ids})')
    for x in events(code, p["fight"], f"dataType:Casts,filterExpression:{find}", t0, t1):
        w = who.get(x.get("sourceID"))
        # 절정, 승천처럼 딜러도 쓰는 기술은 힐러가 쓴 것만 센다. 자기에게 쓴 외생기도 뺀다
        if w and not (x["abilityGameID"] in HEALCD and w["role"] != "힐러") and not (x["abilityGameID"] in GIVEN and x.get("targetID") in (x["sourceID"], None, -1)):
            on = who.get(x.get("targetID"))
            used.append((x["timestamp"] - t0, x["abilityGameID"], w["class"], on and on["role"], x["sourceID"]))
    cast = collections.defaultdict(list)      # 기술마다 쓴 시각. 쫄 여럿이 함께 쓴 것(5초 안)은 한 번으로 센다
    friends = {p["names"].get(i) for i in SHARED | HEALCD | GIVEN | TAUNT | LUST}      # 대마법 지대처럼 우리 편 기술이 적의 것으로 적히기도 한다
    for x in events(code, p["fight"], "dataType:Casts,hostilityType:Enemies", t0, t1):
        i, t = x.get("abilityGameID"), x["timestamp"] - t0
        if p["names"].get(i) in friends:
            continue
        if x["type"] == "cast" and i and i != 1 and (not cast[i] or t - cast[i][-1][1] > 5000):
            cast[i].append([t, t])
        elif x["type"] == "cast" and i and i != 1:
            cast[i][-1][1] = t
    g = report(code, "graph(fightIDs:$f,dataType:DamageTaken,viewBy:Ability,startTime:$s,endTime:$e)", f=[p["fight"]], s=t0, e=t1)["graph"]["data"]["series"]
    flow = next((x for x in g if x["name"] == "Total"), None)
    hurt = {}
    for x in g:
        if x is not flow and x.get("guid") not in (None, 1):
            hurt[x["name"]] = hurt.get(x["name"], 0) + x["total"]
    return {**p, "used": used, "cast": {i: [t for t, _ in v] for i, v in cast.items()}, "hurt": hurt, "step": flow and flow["pointInterval"], "flow": flow["data"] if flow else [], "length": t1 - t0}


def heavy(q, t):
    """t(ms)부터 10초 동안 공대가 받은 피해가 그 전투 평균의 몇 배인지."""
    if not q["flow"] or not q["step"]:
        return None
    mean = sum(q["flow"]) / len(q["flow"])
    near = q["flow"][int(t / q["step"]):int((t + 10000) / q["step"]) + 1]
    return max(near) / mean if near and mean else None


def cmd_study(a):
    """잡은 공대가 그 네임드를 어떻게 넘겼는지. 무엇을 공부할지는 읽는 쪽이 고르므로 재료를 한 번에 준다."""
    ours, begin, end = None, 0, None
    when = lambda t: (int(t.split(":")[0]) * 60 + int(t.split(":")[1])) * 1000
    if a.log:
        ours = pace(code_of(a.log), which(code_of(a.log), a.boss))
        f = ours["f"]
        number, name, level, raid = f["encounterID"], f["name"], f["difficulty"], ""
        raid_only(ours)
        begin = 0 if f["kill"] else max(0, ours["length"] - 60000)
    else:
        number, name, level, raid = boss_id(a.boss)
    try:
        begin, end = when(a.start) if a.start else begin, when(a.to) if a.to else None
    except (ValueError, IndexError):
        raise Stop("시각은 4:30처럼 적으세요")
    qs, near = [], []
    rows = [x for x in kills(number, level) if not ours or x[0]["report"]["code"] != ours["code"]]
    with ThreadPoolExecutor(3) as t:
        def one(x):
            try:
                return pace(x[0]["report"]["code"], x[0]["report"]["fightID"]), x[1]
            except Spent:
                raise
            except Stop:
                return None
        for i in range(0, len(rows), REFS):
            got = [x for x in t.map(one, rows[i:i + REFS]) if x]
            qs, near = qs + [q for q, _ in got], near + [k for _, k in got]
            if len(qs) >= 3:
                break
    qs, near = qs[:REFS], near[:REFS]
    if not qs:
        raise Stop(f"{name} {LEVEL.get(level, '')}을(를) 잡은 공개 로그가 아직 없음. 영웅 로그를 보려면 \"영웅 {name}\"처럼 난이도를 붙이고, 공략이 필요하면 deep에 맡긴다")
    n, names = len(qs), {}
    for q, kr in sorted(zip(qs, near), key=lambda x: x[1]):
        names.update(q["names"])
    end = end or max(q["length"] for q in qs)
    if begin >= max(q["length"] for q in qs):
        raise Stop(f"잡은 공대는 모두 {clock(max(q['length'] for q in qs))} 전에 끝나서 그 뒤는 볼 것이 없음")
    healers = lambda q: "·".join(sorted(HEALER.get((w["class"], w["spec"]), CLASS_KR.get(w["class"], w["class"])) for w in q["who"].values() if w["role"] == "힐러"))
    print(f"{name} {LEVEL.get(level, '')}{' (' + raid + ')' if raid else ''}: 잡은 공대 {n}곳{'' if all(near) else f'(한국 {sum(near)}곳, 나머지는 해외라 기술 이름이 그 나라 말일 수 있음)'}, 킬 시간 {clock(min(q['length'] for q in qs))}~{clock(max(q['length'] for q in qs))}. 볼 구간 {clock(begin)}~{clock(end)}")
    if ours:
        print(f"우리: 가장 멀리 간 {nth(ours)}가 {clock(ours['length'])}에 {'킬' if ours['f']['kill'] else '끝남'}. " + ("그 1분 전부터 보여줌. 처음부터 보려면 --from 0:00" if begin and not a.start else ""))
    for k, q in enumerate(qs, 1):
        print(f"공대{k} {link(q['code'], q['fight'])} {clock(q['length'])}, 힐러 {healers(q)}")
    # 적의 기술: 절반 넘는 공대에서 나오고, 너무 잦지 않은 것. 몇 번째인지로 맞춘다(딜에 따라 시각이 밀리므로)
    mid = statistics.median
    skill = {}
    for i in {i for q in qs for i in q["cast"]}:
        has = [q["cast"][i] for q in qs if i in q["cast"]]
        if len(has) * 2 > n and mid(map(len, has)) <= 14 and names.get(i):
            skill[i] = has
    labels = {}      # 번호 → 이름. 이름이 같은 번호가 거의 같은 때 나오면 하나만 둔다
    for i, has in sorted(skill.items(), key=lambda x: -sum(map(len, x[1]))):
        if not any(names[i] == names[k] and abs(has[0][0] - skill[k][0][0]) < 8000 for k in labels):
            labels[i] = names[i]
    turns = []      # (가운데 시각, 번호, 몇 번째, 공대마다의 시각)
    for i in labels:
        for k in range(int(mid(map(len, skill[i])))):
            at = {j: q["cast"][i][k] for j, q in enumerate(qs) if len(q["cast"].get(i, [])) > k}
            turns.append((mid(at.values()), i, k + 1, at))
    turns.sort(key=lambda x: x[0])
    print("\n== 적이 쓰는 기술과 시각 (가운데 값. ±는 공대끼리 벌어진 정도라 크면 체력이나 쫄 처치로 넘어가는 것일 수 있음)")
    for i in dict.fromkeys(x[1] for x in turns if begin <= x[0] <= end):
        own_ = [x for x in turns if x[1] == i and begin <= x[0] <= end]
        gap = mid((max(x[3].values()) - min(x[3].values())) / 2000 for x in own_)
        print(f"{labels[i]}({i}): " + " ".join(clock(x[0]) for x in own_) + (f" ±{gap:.0f}초" if gap >= 5 else ""))
    # 거의 같은 때 나오는 기술은 한 순간으로 묶는다
    spots = []      # [가운데 시각, [(번호, 몇 번째)], 공대마다의 시각]
    for t, i, k, at in turns:
        if spots and t - spots[-1][0] <= 3000:
            spots[-1][1].append((i, k))
            for j, u in at.items():
                spots[-1][2][j] = min(u, spots[-1][2].get(j, u))
        else:
            spots.append([t, [(i, k)], dict(at), None])
    call = lambda x: x[3] or ", ".join(f"{labels[i]} {k}번째" for i, k in x[1])

    def tied(at, t):
        """그 시각에 가장 가까운 순간의 번호. at은 순간마다 그 공대에서 나온 시각."""
        c = [(abs(t - u), n_) for n_, u in at.items() if -4000 <= t - u <= 10000]
        return min(c)[1] if c else None
    timed = lambda: [{n_: x[2][j] for n_, x in enumerate(spots) if j in x[2]} for j in range(n)]
    times = timed()
    # 적의 기술 기록이 없는 때(쫄, 단계가 바뀔 때)에 여러 공대가 함께 쓴 공생기도 한 순간으로 본다. 바로 앞 기술에서 몇 초 뒤인지로 맞춘다
    loose = collections.defaultdict(list)
    for j, q in enumerate(qs):
        for t, i, cls, on, by in q["used"]:
            if i in SHARED | HEALCD and tied(times[j], t) is None:
                prior = max(((u, n_) for n_, u in times[j].items() if u <= t), default=None)
                if prior:
                    loose[prior[1]].append((t - prior[0], j, t))
    more_ = []
    for n_, v in loose.items():
        if len({j for _, j, _ in v}) * 2 > n:
            at, off = {}, mid(d for d, _, _ in v)
            for d, j, t in sorted(v):
                if abs(d - off) <= 15000:
                    at.setdefault(j, t)
            if len(at) * 2 > n:
                more_.append((n_, mid(at[j] - times[j][n_] for j in at), at))
    after_ = {}      # 새 순간 → (앞 순간, 몇 ms 뒤). 우리 로그에서 같은 때를 찾는 데 쓴다
    for n_, off, at in more_:
        x = [spots[n_][0] + off, [], at, f"{call(spots[n_])} {off / 1000:.0f}초 뒤(적의 기술 기록은 없음)"]
        after_[id(x)] = (spots[n_], off)
        spots.append(x)
    spots.sort(key=lambda x: x[0])
    times = timed()
    listing = lambda c: ", ".join(f"{names.get(i) or i}{f' {k}번' if k > 1 else ''}" for i, k in c.most_common())
    plan = collections.defaultdict(lambda: [collections.Counter(), set()])
    for j, q in enumerate(qs):
        for t, i, cls, on, by in q["used"]:
            x = tied(times[j], t)
            if i in SHARED | HEALCD and x is not None:
                plan[x][0][i] += 1
                plan[x][1].add(j)
    own, reach = collections.defaultdict(list), {}
    if ours:
        names = {**ours["names"], **names}
        reach = {n_: min(ours["cast"][i][k - 1] for i, k in x[1] if len(ours["cast"].get(i, [])) >= k) for n_, x in enumerate(spots) if any(len(ours["cast"].get(i, [])) >= k for i, k in x[1])}
        for n_, x in enumerate(spots):
            if id(x) in after_:
                base, off = after_[id(x)]
                k = next(i for i, y in enumerate(spots) if y is base)
                if k in reach and reach[k] + off < ours["length"]:
                    reach[n_] = reach[k] + off
        reach = {n_: t for n_, t in reach.items() if abs(t - spots[n_][0]) <= 60000}      # 훨씬 일찍 나온 것은 기믹을 놓쳐 나온 것일 수 있어 같은 순간으로 보지 않는다
        for t, i, cls, on, by in ours["used"]:
            x = tied(reach, t)
            if i in SHARED | HEALCD and x is not None:
                own[x].append(names.get(i) or str(i))
    # 한 공대의 분배를 통째로. 우리와 힐러 조합이 가장 비슷한 곳
    def alike_(q):
        have = collections.Counter(w["class"] for w in q["who"].values() if w["role"] == "힐러")
        want = collections.Counter(w["class"] for w in ours["who"].values() if w["role"] == "힐러") if ours else have
        return sum((have & want).values()), near[qs.index(q)]
    best = max(qs, key=alike_)
    home = qs.index(best)      # 링크와 분배 예시로 쓸 공대
    def there(x):
        """그 순간을 잡은 공대의 로그에서 여는 링크. 그 공대에 없으면 다른 공대의 것."""
        k = home if home in x[2] else min(x[2])
        return go(clock(x[0]), f"{link(qs[k]['code'], qs[k]['fight'])}&type=casts{window(qs[k]['f']['startTime'], max(0, x[2][k] - 5000), x[2][k] + 15000)}")
    print("\n== 공생기와 힐 쿨기를 쓴 때 (몇 곳이 그때 썼나. 피해는 그 뒤 10초의 최고치가 전투 평균의 몇 배인지. 시각을 누르면 잡은 공대 한 곳의 그 순간이 열림)")
    shown, peak = 0, []
    for n_, x in enumerate(spots):
        got = plan[n_] if n_ in plan else [collections.Counter(), set()]
        big = [h for h in (heavy(qs[j], t) for j, t in x[2].items()) if h is not None]
        big = mid(big) if big else 0
        if begin <= x[0] <= end and (len(got[1]) * 2 >= n or big >= 1.6):
            shown += 1
            peak.append((n_, x[0], max(1, round(sum(got[0].values()) / n)), big))
            print(f"{there(x)} {call(x)} | 피해 {big:.1f}배 | {len(got[1])}/{n}곳{': ' + listing(got[0]) if got[0] else ''}" + (f" | 우리: {', '.join(own[n_]) or '없음'}" if n_ in reach else ""))
    if not shown:
        print("절반 넘는 공대가 같은 때에 쓴 것이 없음. 아래 한 공대의 순서를 본다")
    # 외생기, 도발, 블러드는 기술 이름까지만 모은다
    group = collections.defaultdict(lambda: [collections.Counter(), set(), collections.Counter(), []])
    taunt, lust = collections.defaultdict(lambda: [set(), []]), []
    for j, q in enumerate(qs):
        for t, i, cls, on, by in q["used"]:
            if not begin <= t <= end and i not in LUST:
                continue
            spot = tied(times[j], t)
            x = None if spot is None else ", ".join(dict.fromkeys(labels[k] for k, _ in spots[spot][1]))
            if i in GIVEN and x:
                g = group[x]
                g[0][i] += 1
                g[1].add(j)
                g[2][on or "?"] += 1
                g[3].append(spots[spot][0])
            elif i in TAUNT and x and on is None:
                taunt[x][0].add(j)
                taunt[x][1].append(t - times[j][spot])
            elif i in LUST:
                lust.append((j, t))
    for label, (c, who, on, at) in sorted(group.items(), key=lambda x: (-len(x[1][1]), -sum(x[1][0].values())))[:5]:
        if len(who) * 2 >= n:
            print(f"외생기: {label} 때 {len(who)}/{n}곳, 받은 사람 {', '.join(f'{k} {v}번' for k, v in on.most_common())} ({listing(c)}), 준 시각 {', '.join(clock(t) + (f' {k}번' if k > 1 else '') for t, k in sorted(collections.Counter(at).items()))}")
    after = lambda v: (lambda m: f"{m:.0f}초 뒤" if m >= 1 else f"{-m:.0f}초 앞" if m <= -1 else "바로 그때")(mid(v) / 1000)
    swap = [f"{k} {len(v)}/{n}곳(기술 {after(d)})" for k, (v, d) in sorted(taunt.items(), key=lambda x: -len(x[1][0])) if len(v) * 2 >= n]
    if swap:
        print("도발이 나온 때(탱커 인계일 수 있음):", ", ".join(swap[:4]))
    first = {j: sorted({round(t / 1000) for k, t in lust if k == j}) for j in range(n)}
    print("블러드:", " / ".join(f"공대{j + 1} " + " ".join(clock(t * 1000) for t in v) for j, v in first.items() if v) or "기록 없음")
    order = collections.OrderedDict()      # 같은 순간에 쓴 것끼리 묶는다
    for t, i, cls, on, by in best["used"]:
        if i in SHARED | HEALCD and begin <= t <= end:
            order.setdefault(tied(times[home], t), []).append(f"{clock(t)} {names.get(i) or i}({CLASS_KR.get(cls, cls)})")
    order = [(f"{call(spots[x])}: " if x is not None else "그 밖: ") + ", ".join(v) for x, v in order.items()]
    print(f"\n== 공대{home + 1}의 분배 전체{' (힐러 조합이 우리와 가장 비슷함: 우리 ' + healers(ours) + ')' if ours else ''}\n" + ("\n".join(order) or "없음"))
    # 배정을 짤 때 쓴다. 쿨타임은 로그에 없으므로, 같은 사람이 다시 쓴 짧은 간격으로 대신한다. 어쩌다 쿨타임이 줄어든 한 번을 피하려고 둘째로 짧은 것을 쓴다
    gaps = collections.defaultdict(list)
    for q in qs + ([ours] if ours else []):
        turns_ = collections.defaultdict(list)
        for t, i, cls, on, by in q["used"]:
            turns_[by, i].append(t)
        for (by, i), v in turns_.items():
            gaps[i] += [b - a_ for a_, b in zip(v, v[1:]) if b - a_ > 20000]
    if ours:
        mine_ = collections.OrderedDict()
        for t, i, cls, on, by in ours["used"]:
            if i in SHARED | HEALCD:
                mine_.setdefault((by, i, cls), []).append(clock(t))
        print(f"\n== 우리 {nth(ours)}에서 쓴 공생기와 힐 쿨기 (배정 제안은 여기 있는 것으로만 짠다. 이 트라이에 안 쓴 것은 안 나옴)\n" + (", ".join(f"{names.get(i) or i}({CLASS_KR.get(cls, cls)}) {' '.join(v)}" for (by, i, cls), v in mine_.items()) or "없음"))
    had = [i for i in dict.fromkeys(i for q in ([ours] if ours else qs) for t, i, cls, on, by in q["used"] if i in SHARED | HEALCD) if gaps[i]]
    print("같은 사람이 다시 쓴 짧은 간격(이보다 촘촘한 배정은 쿨타임이 안 될 수 있음): " + ", ".join(f"{names.get(i) or i} {clock(sorted(gaps[i])[1 if len(gaps[i]) > 2 else 0])}" for i in had))
    if ours and peak:
        LATE, least = 9000, lambda i: sorted(gaps[i])[1 if len(gaps[i]) > 2 else 0]      # 그 순간의 9초 안에만 돌아오면 쓸 수 있다고 본다
        put, moving = collections.defaultdict(list), {x[0] for x in peak}      # 고쳐 놓을 순간이 아닌 때에 쓴 것은 그대로 둔다
        for t, i, cls, on, by in ours["used"]:
            if i in SHARED | HEALCD and gaps[i]:
                put[by, i] += [] if tied(reach, t) in moving else [(t, None)]

        def ready(who, t):
            """그 사람이 t쯤에 쓸 수 있는 시각. 안 되면 None."""
            gap = least(who[1])
            u = t
            for v, _ in sorted(put[who]):
                if abs(u - v) < gap:
                    if v > u:
                        return None
                    u = v + gap
            return u if u <= t + LATE and all(abs(u - v) >= gap for v, _ in put[who]) else None

        def give(n_, t):
            c = [(plan[n_][0][who[1]] if n_ in plan else 0, -least(who[1]), -u, who, u) for who in list(put) if not any(m_ == n_ for _, m_ in put[who]) for u in [ready(who, t)] if u is not None]
            if c:
                *_, who, u = max(c, key=lambda x: x[:3])
                put[who].append((u, n_))
        for turn in range(max(x[2] for x in peak)):      # 모든 순간에 하나씩 먼저 놓고, 많이 쓴 순간부터 더 놓는다
            for n_, t, need, big in sorted(peak, key=lambda x: (-x[2], -x[3])):
                if need > turn:
                    give(n_, t)
        print("\n== 우리 배정 초안 (추정. 도구가 짠 것. 다시 쓴 간격을 지키고, 순간마다 잡은 공대가 쓴 개수만큼 놓았다. '우리 배정' 칸에는 이것을 쓴다. 바꿔 달라고 하면 간격을 지키고, 옮겨서 비는 순간을 함께 말한다)")
        for n_, t, need, big in peak:
            mine__ = sorted((u, names.get(who[1]) or str(who[1]), CLASS_KR.get(p_cls, p_cls)) for who, v in put.items() for u, m_ in v if m_ == n_ for p_cls in [ours["who"].get(who[0], {}).get("class", "?")])
            print(f"{clock(t)} {call(spots[n_])}: " + (", ".join(f"{k}({c})" + (f" {clock(u)}에" if u - t > 1000 else "") for u, k, c in mine__) or "돌아온 것이 없음") + f" (잡은 공대는 보통 {need}개)")
        if begin < ours["length"]:
            print("앞에서 쓴 것이 달라지면 이 초안도 달라진다")
    hurt = collections.Counter()
    for q in qs:
        whole_ = sum(q["hurt"].values()) or 1
        for k, v in q["hurt"].items():
            hurt[k] += 100 * v / whole_ / n
    print("\n공대가 가장 많이 맞은 기술(전투 전체, 평타 빼고): " + ", ".join(f"{k} {v:.0f}%" for k, v in hurt.most_common(8)))
    print("여기 없는 것: 기믹 설명, 자리, 누가 무엇을 맡았는지. 기믹은 공략에서, 자리는 아래 리플레이에서 본다")
    days = sorted(head(q["code"])["startTime"] for q in qs)
    span = "~".join(dict.fromkeys("%d월 %d일" % time.gmtime(t / 1000 + 9 * 3600)[1:3] for t in (days[0], days[-1])))
    print(f"\n== 결론 바로 아래에 글자 그대로 붙일 줄\n⚠️ **참고용 추정이에요.** 시각과 횟수는 잡은 공대 {n}곳({span} 킬)의 로그에서 센 값이고, 해석과 배정은 추측이라 실제와 다를 수 있어요. 로그와 리플레이로 확인해 주세요.")
    did(f"{name} 공부", None, None, None)
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        film(load(best["code"], best["fight"]), begin, None, None, f"{name} 잡은 공대의 리플레이" + (f" ({clock(begin)}부터)" if begin else ""))
    print("\n".join(x for x in text.getvalue().split("\n") if x.startswith(VIEW)))


def moment(got, mid, say):
    """리플레이를 멈춘 그 순간을 글로 돌려준다. say는 볼 사람이나 적의 이름(이름을 가린 화면에서는 "도적 2" 같은 직업)이고, 없으면 공대 전체다. got은 moves가 만든 자료."""
    now, units, foes, nm = mid / 1000, got["units"], got["foes"], got["names"]
    last = lambda pts, t: next((x for x in reversed(pts) if x[0] <= t), None)
    dead = lambda u, t: any(f <= t and not any(f + 3 < x[0] <= t for x in u["pts"]) for f in u["falls"])
    there = lambda a, t: a["pts"][0][0] - .5 <= t <= a["pts"][-1][0] + 2.5
    who = lambda u: u["name"] if u["me"] else u["job"]
    aim = lambda u: next((x for x in reversed(u["aim"]) if now - 4 < x[0] <= now), None)
    at = lambda t: clock(max(0, t) * 1000)
    alive, up_ = [u for u in units if not dead(u, now)], [a for a in foes if there(a, now)]
    down = sorted((max(f for f in u["falls"] if f <= now), who(u)) for u in units if dead(u, now))
    out = [f"{at(now)}에 {len(units)}명 중 {len(alive)}명 생존(죽어 있는 사람: " + (", ".join(f"{at(t)} {n}" for t, n in down[-8:]) + (f" 등 {len(down)}명" if len(down) > 8 else "") or "없음") + "). 보스 체력: " + (", ".join(f"{a['name']} {last(a['pts'], now)[3]}%" for a in up_ if a["boss"] and last(a["pts"], now)) or "없음")
           + ". 나와 있는 쫄: " + (", ".join(f"{n} {c}마리" for n, c in collections.Counter(a["name"] for a in up_ if not a["boss"]).items()) or "없음")]
    blows = collections.defaultdict(list)
    for a in foes:
        for t, i, n, on in a.get("did", []):
            if now - 10 <= t <= now + 3 and (n > 1 or nm[i] != "평타"):
                blows[a["name"], nm[i]].append((t, n, on))
    out.append("적이 맞힌 기술(10초 전~3초 뒤, 한 명만 맞은 평타는 뺌): " + ("; ".join(f"{k[1]}({k[0]}) " + ", ".join(f"{at(t)} {f'{n}명' if n > 1 else who(units[on])}" for t, n, on in v[:4]) + (f" 등 {len(v)}번" if len(v) > 4 else "") for k, v in sorted(blows.items(), key=lambda x: -max(y[1] for y in x[1]))[:8]) or "없음"))
    called_ = lambda u: u["name"] if u["me"] or u["name"] == say else u.get("as", u["job"])      # 이름으로 물었을 때만 이름으로 답한다
    bare = lambda s: re.sub(r"^(탱커|힐러|근딜|원딜)(?=.)", "", (s or "").replace(" ", ""))
    u, a = next((u for u in units if u["name"] == say), None) or next((u for u in units if say and bare(say) == bare(u.get("as"))), None), next((a for a in up_ if a["name"] == say), None)
    if say and not u and not a:
        raise Stop(f"{at(now)}에 {say}은(는) 이 전투에 없음. 나와 있는 적: " + (", ".join(sorted({x['name'] for x in up_})) or "없음"))
    if u:
        p, near = last(u["pts"], now) or (u["pts"] or [None])[0], [x[3] for x in u["pts"] if now - 10 <= x[0] <= now]
        piles = {}
        for t, i, c in u["pile"]:
            if t <= now:
                piles[i] = c
        out.append(f"== {called_(u)} ({u['job']}) 기준")
        out.append("이미 죽어 있음" if dead(u, now) else (f"체력 {p[3]}%" if p else "체력 기록 없음") + (f", 앞 10초 동안 {min(near)}~{max(near)}%" if near else "") + ". 중첩: " + (", ".join(f"{nm[i]} {c}중첩" for i, c in piles.items() if c > 1) or "없음"))
        seen = [x for x in u["hits"] if now - 10 <= x[0] <= now + 3]
        out.append("맞은 기술(최대 체력의 %, 흡수한 것도 넣음. 4%보다 약한 것은 뺌): " + (", ".join(f"{at(t)} {nm[i]} {v}%" for t, i, v in seen) or "없음"))
        out.append("쓴 기술: " + (", ".join(f"{at(t)} {nm[i]}" for t, i in u["cast"] if now - 10 <= t <= now + 3) or "없음"))
        to = aim(u)
        name = (called_(units[to[1]]) if u["job"] == "힐러" and to[1] >= 0 else to[2] if len(to) > 2 else None) if to else None
        by = [x["name"] for x in up_ if (lambda s: s and units[s[3]] is u and now - s[0] < (8 if x["boss"] else 4))(next((s for s in reversed(x.get("did", [])) if s[0] <= now and nm[s[1]] == "평타" and s[2] == 1), None))]
        heals = sum(1 for x in alive if x["job"] == "힐러" and aim(x) and aim(x)[1] == units.index(u))
        far = lambda b: round(((p[1] - b[1]) ** 2 + (p[2] - b[2]) ** 2) ** .5 / 10)
        out.append(f"타겟: {name or '없음'}. 이 사람을 때리던 적: " + (", ".join(f"{k} {c}마리" if c > 1 else k for k, c in collections.Counter(by).items()) or "없음") + f". 힐 타겟으로 잡은 힐러 {heals}명")
        if p:
            gap = [(b["name"], far(last(b["pts"], now))) for b in up_ if b["boss"] and last(b["pts"], now)] + sorted(((x["job"], far(last(x["pts"], now))) for x in alive if x is not u and x["job"] in ("힐러", "탱커") and last(x["pts"], now)), key=lambda x: x[1])[:3]
            out.append("거리(야드): " + ", ".join(f"{k} {v}" for k, v in gap))
        fell = next((f for f in u["falls"] if f > now), None)
        if fell:
            out.append(f"이 사람은 {at(fell)}에 죽음({fell - now:.0f}초 뒤)")
    elif a:
        on = collections.Counter(who(x) for x in alive if x["job"] != "힐러" and aim(x) and (aim(x) + [None])[2] == say)
        out.append(f"== {say} 기준\n타겟으로 잡은 사람: " + (", ".join(f"{k} {c}명" for k, c in on.items()) or "없음") + "\n맞힌 기술: " + (", ".join(f"{at(t)} {nm[i]} {f'{n}명' if n > 1 else who(units[o])}" for t, i, n, o in a.get("did", []) if now - 10 <= t <= now + 3)[:600] or "없음"))
    return "\n".join(out)


def film(p, mid, me, ds=None, label=None, say=None, ask=False):
    """전투 전체의 리플레이 화면을 만들고, mid(ms)부터 보여준다."""
    f, t0 = p["f"], p["f"]["startTime"]
    if ds is None:
        ds = [x for x in events(p["code"], p["fight"], "dataType:Deaths", t0, f["endTime"]) if x["type"] == "death" and x.get("targetID") in p["who"]]
    casts = cast_log(p)
    aim = aims(p, casts)
    got = moves(p, ds, me, mid, aim, casts)
    if not got:
        raise Stop("이 로그에는 위치 기록이 없음")
    near = [x for x in ds if mid - 20000 <= x["timestamp"] - t0 <= mid + 15000]
    print(f"{title(p)}\n전투 전체의 움직임을 화면으로 만들었음. {clock(mid)} 앞뒤에 죽은 사람: " + (", ".join(f"{clock(x['timestamp'] - t0)} {'나' if x['targetID'] == me else side(p['who'][x['targetID']])} {killed(p, x)}" for x in near) or "없음"))
    work = targets(p, ds, me, aim)
    if ask:
        print(moment(got, mid, p["who"][me]["name"] if say in ("나", "내") and me in p["who"] else None if say in (None, "공대") else say))
    print(at_work(work, mid))
    screen("fight", f"{p['code']}-{p['fight']}-재생-{clock(mid).replace(':', '분')}초", {**crew(p, ds, me), **({"n": "잡은 공대"} if label else {}), "replay": got, "aim": work, "from": mid / 1000}, label or f"{nth(p)} {clock(mid)}부터 재생")
    did(f"{f['name']} {nth(p)} {clock(mid)}부터 리플레이", p["code"], head(p["code"])["startTime"], None)


def cmd_replay(a):
    """전투 전체를 전장에서 움직이는 화면으로 만든다. --at을 적으면 그 시각부터 보여준다."""
    p = load(code_of(a.code), a.fight)
    f, t0, me = p["f"], p["f"]["startTime"], mine(p, [c["name"] for c in characters(a.char)], False)
    ds = [x for x in events(p["code"], p["fight"], "dataType:Deaths", t0, f["endTime"]) if x["type"] == "death" and x.get("targetID") in p["who"]]
    mid = ds[0]["timestamp"] - t0 if ds else 0
    if a.at:
        try:
            mid = (int(a.at.split(":")[0]) * 60 + int(a.at.split(":")[1])) * 1000
        except (ValueError, IndexError):
            raise Stop("시각은 4:30처럼 적으세요")
        if mid > f["endTime"] - t0:
            raise Stop(f"이 전투는 {clock(f['endTime'] - t0)}에 끝나서 그 시각은 볼 수 없음")
    film(p, mid, me, ds, say=a.who, ask=bool(a.at))


def cmd_query(a):
    with open(a.file, encoding="utf-8-sig") as f:
        q = f.read()
    if re.search(r"\bmutation\b", q):
        raise Stop("조회만 할 수 있음")
    s = json.dumps(wcl(q, json.loads(a.vars), meter=False), ensure_ascii=False)
    print(s[:a.max] + (f"\n(전체 {len(s):,}자 중 {a.max:,}자만 보임. 조회 범위를 줄이거나 --max로 늘림)" if len(s) > a.max else ""))


def utf8():
    """윈도우 콘솔에서도 한글과 그림 글자가 깨지지 않게 한다."""
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8", errors="replace")


def main():
    utf8()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    add = lambda n, fn: (lambda s: (s.set_defaults(fn=fn), s)[1])(sub.add_parser(n))
    add("start", cmd_start).add_argument("--renewed", action="store_true", help=argparse.SUPPRESS)
    s = add("update", cmd_update)
    s.add_argument("--off", action="store_true")
    s.add_argument("--on", action="store_true")
    add("setup", cmd_setup)
    add("check", cmd_check)
    add("wait", cmd_wait)
    add("open", cmd_open).add_argument("page", nargs="?", help="화면 파일 이름. 적지 않으면 마지막에 만든 것")
    s = add("me", cmd_me)
    s.add_argument("pairs", nargs="+", help="<캐릭터> <서버>를 이어 적는다")
    add("forget", cmd_forget).add_argument("name")
    s.add_argument("--region", default="kr")
    s = add("recent", cmd_recent)
    s.add_argument("--n", type=int, default=10)
    s.add_argument("--char")
    s = add("week", cmd_week)
    s.add_argument("--char")
    s.add_argument("--more", action="store_true", help="자세한 기록과 표까지")
    s = add("fights", cmd_fights)
    s.add_argument("code")
    s.add_argument("--char")
    s.add_argument("--more", action="store_true", help="자세한 기록과 표까지")
    for n, fn in (("death", cmd_death), ("compare", cmd_compare), ("mechanic", cmd_mechanic)):
        s = add(n, fn)
        s.add_argument("code")
        s.add_argument("fight")
        s.add_argument("--char")
        s.add_argument("--more", action="store_true", help="자세한 기록과 표까지")
        if n == "death":
            s.add_argument("--sec", type=int, default=12)
        if n == "mechanic":
            s.add_argument("--id", required=True)
            s.add_argument("--from", dest="start", help="비교를 시작할 전투 시각. 예: 3:45")
            s.add_argument("--to", help="비교를 끝낼 전투 시각. 예: 4:30")
    s = add("replay", cmd_replay)
    s.add_argument("code")
    s.add_argument("fight")
    s.add_argument("--char")
    s.add_argument("--at", help="볼 전투 시각. 예: 4:30. 적지 않으면 첫 사망")
    s.add_argument("--who", help="누구 기준으로 볼지. 캐릭터나 적의 이름, 또는 공대")
    s = add("study", cmd_study)
    s.add_argument("boss", help="네임드 이름. 난이도를 안 적으면 신화. 예: 울라텍, \"영웅 울라텍\"")
    s.add_argument("--log", help="우리 로그. 적으면 우리가 가장 멀리 간 곳부터 보여주고 우리 생존기도 나란히 놓는다")
    s.add_argument("--from", dest="start", help="볼 구간의 시작. 예: 4:00")
    s.add_argument("--to", help="볼 구간의 끝")
    s = add("query", cmd_query)
    s.add_argument("file")
    s.add_argument("--vars", default="{}")
    s.add_argument("--max", type=int, default=6000)
    a = ap.parse_args()
    global _char
    _char = getattr(a, "char", None)
    buf = io.StringIO()
    long = a.cmd in ("week", "fights", "death", "compare", "mechanic", "replay", "study")

    def told():
        """받아 적은 결과를 간단하게, 또는 --more면 전체를 보여준다."""
        text = buf.getvalue()
        if text.strip():
            print(spoken(brief(text, getattr(a, "more", False))))
        buf.truncate(0)
        buf.seek(0)
    try:
        with contextlib.redirect_stdout(buf) if long else contextlib.nullcontext():
            a.fn(a)
        told()
        finish(a)
        tidy()
    except Spent:
        _did.clear()
        told()
        blocked(a)
    except Stop as e:
        told()
        sys.exit(str(e))


if __name__ == "__main__":
    main()
