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
python tools/wow.py fights <로그>                  그날 모든 전투: 결과, 첫 사망, 내 사망, 네임드별 집계
python tools/wow.py death <로그> <전투>            내가 죽기 직전: 맞은 기술, 생명력, 디버프 중첩, 내가 쓴 기술, 생존기를 쓴 시각
                                                  여러 전투는 21,30,41처럼 이어 적는다(6개까지)
python tools/wow.py compare <로그> <전투>          같은 전문화 유저 5명과 비교 (시전, 버프, 피해, 자원)
python tools/wow.py mechanic <로그> <전투> --id 1,2   그 기술을 잡은 공대 5곳과 비교 (맞은 횟수, 중첩, 해제, 차단)
                                                  한 구간만 보려면 --from 3:45 --to 4:30
python tools/wow.py query <파일.graphql> [--vars JSON]  위에 없는 조회

<로그>는 주소나 코드, <전투>는 전투 번호 또는 last. 등록한 캐릭터가 여럿이면 그 전투에 나온 캐릭터를 알아서 찾는다. 하나만 보려면 --char <이름>.
"""
import argparse, base64, collections, gzip, hashlib, json, os, re, shutil, ssl, statistics, subprocess, sys, threading, time, webbrowser
import urllib.error, urllib.parse, urllib.request
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MY = os.path.join(ROOT, "my")
KEY, TOKEN, CHAR, CACHE, METER, DONE = (os.path.join(MY, n) for n in ("key.txt", "token.json", "character.json", "cache", "limit.json", "done.json"))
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
CLASSES = dict(enumerate("죽음의 기사,드루이드,사냥꾼,마법사,수도사,성기사,사제,도적,주술사,흑마법사,전사,악마 사냥꾼,기원사".split(","), 1))      # WCL의 직업 번호
WEEK = 7 * 86400
REFS = 5
SETTLED = 6 * 3600      # 끝난 지 이만큼(초) 지난 로그는 더 바뀌지 않는다고 보고 저장해 둔다
FRESH = 20 * 60         # 아직 더 붙을 수 있는 로그도 이만큼(초) 안에는 받은 전투를 다시 쓴다
RANK_DAYS = 7           # 순위표는 이만큼(일) 다시 쓴다
LIMITS = "rateLimitData{limitPerHour pointsSpentThisHour databaseLimitPerHour databasePointsSpentThisHour pointsResetIn}"
WEEK_COST = 300         # 종합 분석 한 번에 드는 점수(많이 들 때)
CACHE_MB = 300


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
    return f"{'🪫' if points < WEEK_COST or pct < 20 else '🔋'} 로그 조회 한도 {bar(pct)} {pct:.0f}% 남음 · {at_time(until)}에 다시 가득 차요{more}"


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
            _meter.update({"limit": m.get("limit") or 3000, "used": 1e9, "dblimit": m.get("dblimit"), "db": m.get("db", 0),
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
    """저장한 로그가 너무 커지면 오래된 것부터 지운다. my/cache 안의 .gz 파일만 지운다."""
    try:
        files = sorted((e.stat().st_mtime, e.stat().st_size, e.path) for e in os.scandir(CACHE) if e.is_file() and e.name.endswith(".gz"))
    except OSError:
        return
    total = sum(f[1] for f in files)
    for _, size, path in files:
        if total <= CACHE_MB * 1e6:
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
    kinds = {"f": "[Int]", "s": "Float", "e": "Float", "p": "Int"}
    head = "".join(f",${k}:{kinds[k]}" for k in v)
    query, variables = "query($c:String!%s){reportData{report(code:$c){closed:endTime %s}}}" % (head, fields), {"c": code, **v}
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
            r = wcl(query, variables)["reportData"]["report"]
        except Spent:
            r = stale(path)
            if r is None:
                raise
            return r
        if r is None:
            raise Stop(f"{code}: 로그를 볼 수 없음. 비공개이거나 지워진 로그일 수 있음")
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


def load(code, fight):
    """전투 하나의 기본 정보와 참가자."""
    if fight == "last":
        fs = report(code, "fights(killType:Encounters){id}")["fights"]
        if not fs:
            raise Stop("이 로그에는 네임드 전투가 없음")
        fight = fs[-1]["id"]
    fight = int(fight)
    r = report(code, """startTime masterData{actors{id name type subType petOwner} abilities{gameID name}}
      fights(fightIDs:$f){id encounterID name difficulty kill fightPercentage startTime endTime friendlyPlayers}
      playerDetails(fightIDs:$f,includeCombatantInfo:true)""", f=[fight])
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
    return {"code": code, "fight": fight, "f": f, "who": who, "actors": {a["id"]: a for a in r["masterData"]["actors"]},
            "names": {**{a["gameID"]: a["name"] for a in r["masterData"]["abilities"]}, 1: "평타"}}


def mine(p, name):
    """그 전투에 나온 내 캐릭터의 번호. 이름 여럿을 주면 그중 나온 하나."""
    names = [name] if isinstance(name, str) else name
    got = [i for i, w in p["who"].items() if w["name"] in names]
    if not got:
        raise Stop(f"{p['fight']}번 전투에서 {', '.join(names)} 캐릭터를 찾지 못함")
    if len(got) > 1:
        raise Stop(f"{', '.join(p['who'][i]['name'] for i in got)}: 내 캐릭터 이름이 둘 이상 나와 누구인지 알 수 없음. --char로 하나를 고르세요")
    return got[0]


def title(p):
    f = p["f"]
    end = "킬" if f["kill"] else f"전멸(남은 체력 {f['fightPercentage']:.0f}%)"
    return f"{f['name']} {LEVEL.get(f['difficulty'], f['difficulty'])} · {p['fight']}번 전투 · {clock(f['endTime'] - f['startTime'])} · {end}\n내 전투: {link(p['code'], p['fight'])}"


def link(code, fight):
    return f"https://ko.warcraftlogs.com/reports/{code}?fight={fight}"


# ---------- 명령 ----------

# ---------- 그림 ----------
# 답에 그대로 옮기는 표다. 막대 길이와 색을 클로드가 어림하지 않게 여기서 정한다.

COPY = "\n== 답에 옮길 그림 (고른 것만, 글자와 링크를 바꾸지 말고 그대로)"
TAP = "항목을 누르면 내 기록, 보통 값을 누르면 비교한 사람의 기록이 열려요."
KEYS = "🟩 비슷 · 🟨 조금 적음 · 🟥 보통의 40% 미만 · ⬜ 다른 사람도 적게 쓴 구간"


def bar(pct):
    n = min(10, max(0, round(pct / 10)))
    return "█" * n + "░" * (10 - n)


def window(t0, begin, end):
    """링크가 전투의 한 구간만 열게 한다. t0은 로그 안에서 그 전투가 시작한 때, begin과 end는 전투 시각(ms)."""
    return f"&start={int(t0 + begin)}&end={int(t0 + end)}"


def go(text, url):
    """누르면 그 기록이 열리는 글자."""
    return f"[{str(text).replace('[', '(').replace(']', ')')}]({url})" if url else str(text)


def table(*head):
    return "| " + " | ".join(head) + " |\n" + "|---" * len(head) + "|"


def versus(name, me, refs, show, more=False, always=False, url=None, urls=None):
    """표 한 줄. 비교 대상의 범위 안이거나 차이가 작으면 없음. more는 많을수록 나쁜 값, always는 차이가 없어도 보여줄 값.
    항목 이름은 내 기록(url), 보통 값은 거기에 가장 가까운 사람의 기록(urls)으로 열린다."""
    mid = statistics.median(refs)
    name, usual = go(name, url), go(show(mid), urls and urls[min(range(len(refs)), key=lambda n: abs(refs[n] - mid))])
    if more:
        times = round(me / mid, 1) if mid else None
        if me <= max(refs) or times and times < 1.3:
            return f"| 🟩 {name} | **{show(me)}** | {usual} | 비슷하거나 적음 |" if always else None
        mark, text = "🟨" if times and times < 2 else "🟥", f"{times:g}배 많음" if times else "보통은 0"
    else:
        pct = round(100 * me / mid) if mid else 100
        same = me >= min(refs) or pct >= 80
        if same and not always:
            return None
        mark, text = "🟩" if same else "🟥" if pct < 40 else "🟨", f"{bar(pct)} {pct}%"
    return f"| {mark} {name} | **{show(me)}** | {usual} | {text} |"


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
    dead = max(0, round(m["full"] / STEP) - len(cells)) if m.get("full", 0) > m["ms"] else 0      # 죽어서 끝난 판은 뒤를 💀로 채운다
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
    return ", ".join(f"{n} {LEVEL[lv]} {t}번 시도해서 {'잡음' if k else '못 잡음'}" for (n, lv), (t, k) in bosses(fs).items())


def cmd_start(a):
    """준비 상태와 다음 할 일. 첫 대화와 '어떻게 써?'에 이것 하나만 실행하면 된다."""
    if not a.renewed and not os.path.exists(NO_UPDATE):
        try:
            got, new = renew()
        except (Stop, OSError):      # 새 버전을 못 받아도 지금 것으로 계속한다
            got = None
        if got:
            tell(got, new)
            sys.stdout.flush()
            if "tools/wow.py" in got:      # 새 도구로 이어서 실행한다
                sys.exit(subprocess.run([sys.executable, os.path.abspath(__file__), "start", "--renewed"]).returncode)
    try:
        with open(KEY, encoding="utf-8-sig", errors="replace") as f:
            filled = len(re.findall(r"(?m)^[^#=\n]*=[ \t]*\S+", f.read())) >= 2
    except OSError:
        filled = False
    if not filled:
        print("상태: 준비 1/2 · Warcraft Logs 키가 아직 없음\n다음: setup을 실행해 키 발급 화면과 메모장을 열고, 두 값을 붙여넣게 한다. 저장하면 start를 다시 실행한다")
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
        print("상태: 준비 2/2 · 키는 됨. 캐릭터 등록만 남음\n다음: 레이드에 가는 캐릭터를 모두(이름과 서버) 한 번에 묻고 me를 실행한다. 하나여도 된다")
        return
    with ThreadPoolExecutor(3) as t:
        each = list(t.map(lambda c: logs_of(c, 12, "code startTime endTime zone{id}"), cs))
        raid_in = lambda r, c: [f for f, _ in joined(r["code"], c["name"]) if f["difficulty"] in (3, 4, 5)]
        latest = list(t.map(lambda c, rs: next((r for r in rs if raid_in(r, c)), None), cs, each))

        def before(c, rs, new):
            """마지막 레이드 앞 일주일의 다른 레이드. 같은 공격대 로그만 보고, 시간이 겹치는 로그는 받지 않는다."""
            out = []
            for r in rs if new else []:
                if (r["startTime"] < new["startTime"] and new["startTime"] - r["startTime"] < WEEK * 1000 and r["zone"] == new["zone"]
                        and not any(r["startTime"] < x["endTime"] and x["startTime"] < r["endTime"] for x in [new] + out) and raid_in(r, c)):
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
    if len(cs) == 1:
        for x in prior[0]:
            print(f"그 앞 일주일: {say(who, x)}")
    stuck = max((b for b in boss if not boss[b][1]), key=lambda b: boss[b][0], default=None)
    kill = next((b for b in reversed(boss) if boss[b][1]), None)
    ask = ["내 캐릭 이번 주 로그 분석해줘", f"{date} 레이드 분석해줘"]
    ask[1:1] = [f"{c['name']} 이번 주 로그 분석해줘" for c, r in zip(cs, latest) if c is not who and r and time.time() - r["startTime"] / 1000 < WEEK][:1]
    if stuck:
        ask += [f"{stuck[0]}에서 나 왜 자꾸 죽어?", f"우리 공대 {stuck[0]} 어디서 막히는 거야?"]
    if kill:
        ask.append(f"{kill[0]} 킬한 판에서 내 딜(힐) 어땠어? 뭘 고쳐야 해?")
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
OURS = ("CLAUDE.md", "시작하기.txt", "tools/wow.py")      # 새로 받는 파일. 허용 규칙(.claude)과 키, 기록(my)은 건드리지 않는다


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


def did(what, code=None, ms=None, who=None):
    """끝낸 분석을 적어 둔다. 한도가 막히면 이 목록에서 지금 볼 수 있는 것을 고른다."""
    _did.append({"what": what, "code": code, "day": "%d월 %d일" % time.gmtime(ms / 1000 + 9 * 3600)[1:3] if ms else None, "who": who})


def finish(a):
    """명령이 끝나면 한도를 적어 두고, 답에 붙일 한도 한 줄을 준다."""
    cmd = " ".join(sys.argv[1:])
    if _meter:
        note(METER, **_meter)
    if _did:
        note(DONE, **{cmd: {**_did[-1], "at": time.time()}})
    if recall(METER).get("stuck") == cmd and not _spent:
        note(METER, stuck=None)
    if a.cmd in ("setup", "me", "forget", "wait", "query", "update"):
        return
    if _late:
        print(f"\n주의: 한도가 막혀 {day(min(_late) * 1000)}까지 받아 둔 로그로 답함. 그 뒤에 올라온 전투는 빠져 있다고 한 줄로 밝힐 것")
    if _spent:
        blocked(a)
    elif battery():
        print("\n== 한도 (로그를 분석한 답의 맨 마지막 줄에 그대로 붙일 것. 명령을 여럿 실행했으면 마지막에 나온 것 하나만)\n" + battery())


def blocked(a):
    """한도가 막혔을 때 늘 같은 안내. 언제 풀리는지와, 그동안 볼 수 있는 것을 준다."""
    cmd = " ".join(sys.argv[1:])
    if _meter:
        note(METER, **_meter)
    if a.cmd in ("week", "fights", "death", "compare", "mechanic") and not _did:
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
            print(f"| {v['what']} | " + (go(f"{v['day']} {v['who'] or ''}".strip(), link(v["code"], "last").split("?")[0]) if v["code"] else "한 주 전체") + " |")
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
    print(f"이번 시간 사용 {r['pointsSpentThisHour']:.0f}/{r['limitPerHour']} · 순위 조회 {r['databasePointsSpentThisHour']:.0f}/{r['databaseLimitPerHour']} · {r['pointsResetIn'] // 60}분 뒤 초기화")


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
    chars, done = saved(), []
    for name, server in zip(a.pairs[::2], a.pairs[1::2]):
        want = server.replace(" ", "").lower()
        slug = next((x["slug"] for x in rows if want in (x["name"].replace(" ", "").lower(), x["slug"].lower())), None)
        if not slug:
            print(f"등록 못 함: {server} 서버를 찾지 못함. 가능한 서버: " + ", ".join(x["name"] for x in rows[:40]))
            continue
        c = wcl("query($n:String,$s:String,$r:String){characterData{character(name:$n,serverSlug:$s,serverRegion:$r){name classID server{name} recentReports(limit:1){data{startTime}}}}}",
                {"n": name, "s": slug, "r": region})["characterData"]["character"]
        if not c:
            print(f"등록 못 함: {name}-{server} 캐릭터의 공개 로그가 Warcraft Logs에 없음")
            continue
        new = {"name": c["name"], "server": slug, "server_name": c["server"]["name"], "region": region, "class": CLASSES.get(c["classID"])}
        chars = [x for x in chars if (x["name"], x.get("server")) != (new["name"], slug)] + [new]
        done.append(new)
        last = c["recentReports"]["data"]
        print(f"등록함: {called(new)}", f"· 가장 최근 로그 {day(last[0]['startTime'])}" if last else "· 공개 로그 없음. 이름이 맞는지 확인할 것")
    if not done:
        raise Stop("등록한 캐릭터가 없음")
    keep_chars(chars)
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
    r = report(code, """title startTime masterData{actors(type:"Player"){id name subType} abilities{gameID name}}
      fights(killType:Encounters){id encounterID name difficulty kill fightPercentage startTime endTime friendlyPlayers}""")
    fs = r["fights"]
    if not fs:
        raise Stop("이 로그에는 네임드 전투가 없음")
    names = {**{x["gameID"]: x["name"] for x in r["masterData"]["abilities"]}, 1: "평타"}
    cls = {x["id"]: x["subType"] for x in r["masterData"]["actors"]}
    me = {x["id"]: x["name"] for x in r["masterData"]["actors"] if x["name"] in mynames}
    dead, start = collections.defaultdict(list), fs[0]["startTime"]
    while start is not None:
        e = report(code, "events(fightIDs:$f,dataType:Deaths,startTime:$s,endTime:$e,limit:10000){data nextPageTimestamp}",
                   f=[f["id"] for f in fs], s=start, e=fs[-1]["endTime"])["events"]
        for x in e["data"]:
            if x.get("targetID") in cls and x["type"] == "death":
                dead[x["fight"]].append(x)
        start = e["nextPageTimestamp"]
    for k in dead:
        dead[k].sort(key=lambda x: x["timestamp"])
    return r, fs, names, cls, me, dead


def cmd_fights(a):
    code, cs = code_of(a.code), [c["name"] for c in characters(a.char)]
    r, fs, names, cls, me, dead = whole(code, cs)
    by = lambda x: f"{names.get(x.get('killingAbilityGameID'), '알 수 없음')}({x.get('killingAbilityGameID', '-')})"
    print(f"{r['title']} · {day(r['startTime'])} · 전투 {len(fs)}번")
    joined = collections.OrderedDict((n, [f["id"] for f in fs if i in (f["friendlyPlayers"] or [])]) for i, n in me.items())
    if len(cs) > 1:
        print("이 로그의 내 캐릭터: " + (", ".join(f"{n} {len(x)}번({x[0]}~{x[-1]}번 전투)" for n, x in joined.items() if x) or "없음"))
    me = set(me)
    print("번호 | 네임드 | 길이 | 결과 | 첫 사망(시각, 직업, 기술) | 내 사망")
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
        print(f"{f['id']} | {f['name']} {LEVEL.get(f['difficulty'], f['difficulty'])} | {clock(f['endTime'] - f['startTime'])} | {'킬' if f['kill'] else '%.0f%% 남음' % (f['fightPercentage'] or 0)} | {first} | {own}")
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
    did(f"그날 전투 {len(fs)}개 전체: 어디서 무너졌나", code, r["startTime"], ", ".join(n for n, x in joined.items() if x))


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
            res = f"{n}번, 최고 {min(x[1]['fightPercentage'] or 100 for x in fs):.0f}% 남음"
        elif n == 1:
            res = "한 번에 킬"
        else:
            res = f"{n}번 만에 킬" if len(kills) == 1 and fs[-1][1]["kill"] else f"{n}번 중 {len(kills)}번 킬"
        code, f, _, me = (kills or fs)[-1]
        first, all_ = sum(x[2] is not None and x[2] < 3 for x in fs), f"{link(code, 'last').split('?')[0]}?boss={k[0]}&difficulty={k[1]}&type=deaths&source={me}"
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
    print(f"\n== 비교한 판: {fight}번 전투 ({'가장 높은 난이도에서 점수가 가장 낮은 킬' if low else '점수가 아직 없는 킬' if killed else '킬이 없어 가장 오래 간 전투'})")
    try:
        cmd_compare(argparse.Namespace(code=code, fight=fight, char=c["name"], week=pic))
    except Spent:
        print(f"{COPY}\n{pic}\n\n성적까지만 받았고 가장 아쉬운 킬의 비교는 한도가 막혀 못 했다고 말한다")
        raise
    except Stop as e:
        print(f"이 판은 비교하지 못함: {e}\n{COPY}\n{pic}")
    did(f"{c['name']} {date(start)}부터 한 주: 성적과 가장 아쉬운 판")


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
    return f"**{go(f'{num}번 전투, {clock(end * 1000)}에 죽기 직전', url)}**\n\n{table('시각', '생명력', '크게 맞은 것')}\n" + "\n".join(rows)


def death(code, fight, name, sec):
    """전투 하나에서 내가 죽기 직전의 기록을 글로 돌려준다."""
    out, pics = [], []
    print = lambda *x, sep=" ": out.append(sep.join(map(str, x)))
    p = load(code, fight)
    f, me = p["f"], mine(p, name)
    t0, nm = f["startTime"], lambda i: f"{p['names'].get(i, '?')}({i})"
    ds = [x for x in events(p["code"], p["fight"], "dataType:Deaths", t0, f["endTime"]) if x["type"] == "death" and x.get("targetID") in p["who"]]
    print(title(p))
    if not any(x["targetID"] == me for x in ds):
        print("이 전투에서 내 사망 없음")
        return "\n".join(out)
    print("전체 사망 순서:", ", ".join(f"{clock(x['timestamp'] - t0)} {'나' if x['targetID'] == me else p['who'][x['targetID']]['role']}" for x in ds[:12]))
    for n, x in enumerate(ds, 1):
        if x["targetID"] != me:
            continue
        end = x["timestamp"]
        begin = max(t0, end - sec * 1000)
        print(f"\n== {clock(end - t0)}에 {n}번째로 사망 · 마지막 기술 {nm(x.get('killingAbilityGameID'))}. 직전 {sec}초")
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
        print("전투 시각 | 생명력(그 1초 안의 최고~최저) | 맞은 기술 | 디버프 | 내가 쓴 기술(자동 발동도 섞임)")
        for t in sorted(secs):
            x = secs[t]
            print(f"{clock(t * 1000)} | " + (f"{max(x['hp']):.0f}~{min(x['hp']):.0f}%" if x["hp"] else "-"),
                  ", ".join(f"{nm(i)}{times(n)} {man(v)}" for i, (n, v) in sorted(x["hit"].items(), key=lambda h: -h[1][1])) or "-",
                  ", ".join(f"{nm(i)} {v}" for i, v in x["debuff"].items()) or "-",
                  ", ".join(f"{nm(i)}{times(n)}" for i, n in x["cast"].items()) or "-", sep=" | ")
        print("맞은 기술 합계:", ", ".join(f"{nm(i)} {man(v)}" for i, v in taken.most_common(6)) or "없음")
        print(f"받은 치유: 남이 {man(healed[False])}, 스스로 {man(healed[True])}")
        if not any(secs[t]["hp"] or secs[t]["hit"] for t in secs):
            print("죽기 직전의 피해와 생명력 기록이 로그에 없음. 왜 죽었는지는 이 로그로 알 수 없다고 말하고, 전투 링크를 준다")
            continue
        pics.append(last_seconds(p, secs, int((end - t0) // 1000), full, f"{link(p['code'], p['fight'])}&type=deaths&source={me}"))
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
    return "\n".join(out)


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
    """탱커, 힐러, 근접 딜러, 원거리 딜러."""
    if w["role"] != "딜러":
        return w["role"]
    return "근접 딜러" if w["class"] in MELEE and w["spec"] not in RANGED_SPEC or w["spec"] in MELEE_SPEC else "원거리 딜러"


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
    """한 사람의 시전, 버프 유지율, 피해나 치유, 자원을 잰다. until이 있으면 그 길이(ms)까지만 본다."""
    p = p or load(code, fight)
    f, me = p["f"], mine(p, who)
    t0, t1 = f["startTime"], f["endTime"] if until is None else min(f["endTime"], f["startTime"] + until)
    ms = t1 - t0
    span = "fightIDs:$f,startTime:$s,endTime:$e"
    healer = p["who"][me]["role"] == "힐러"
    # 치유량은 공대가 맞은 만큼만 나온다. 힐러는 공대 전체도 함께 본다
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
    if kind in ("탱커", "근접 딜러"):      # 평타가 끊긴 때는 보스와 떨어져 있던 때다
        swing = sorted({e["timestamp"] - t0 for e in events(code, fight, f"dataType:DamageDone,sourceID:{me},abilityID:1", t0, t1) if e.get("sourceID") == me and e["type"] == "damage"})
    if kind == "원거리 딜러":
        broke = stopped(events(code, fight, f"dataType:Casts,sourceID:{me}", t0, t1), me, t1)
    total = lambda k: sum(x.get("total", 0) for x in d[k]["data"].get("entries", []))
    count = lambda k: sum(x.get("total", 0) for g in d[k]["data"].get("entries", []) for y in g.get("entries", []) for x in y.get("details", []))
    out = {"초당 피해": total("dmg") / ms * 1000, "초당 치유": total("heal") / ms * 1000, "초당 받은 피해": total("taken") / ms * 1000,
           "분당 시전": len(times) / ms * 60000, "쉰 시간 %": 100 * sum(b - a - 1500 for a, b in zip(times, times[1:]) if b - a > 2500) / ms,
           "차단": count("ints"), "해제": count("disp")}
    if gain:
        out["버린 자원 %"] = 100 * lost[res] / max(1, gain[res])      # resourceChange에는 버린 것도 들어 있다
    if swing:
        out["보스와 떨어진 시간 %"] = 100 * sum(b - a for a, b in zip([0] + swing, swing + [ms]) if b - a > 5000) / ms
    if broke is not None:
        out["끊은 시전 %"] = broke
    if healer:
        over = sum(x.get("overheal", 0) for x in d["heal"]["data"].get("entries", []))
        out["초과 치유 %"] = 100 * over / max(1, total("heal") + over)
        out["공대 치유 중 내 몫 %"] = 100 * total("heal") / max(1, total("team"))
        out["공대가 받은 초당 피해"] = total("hurt") / ms * 1000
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
    did(f"{boss} {', '.join(str(p['fight']) for p in ps)}번 전투: {what}", ps[0]["code"], head(ps[0]["code"])["startTime"], ", ".join(who))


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
    fell = [clock(t - f["startTime"]) for t in died]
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
    if len(fell) > bool(died):
        print(f"내 사망: {', '.join(fell[:-1] if died else fell)}에 죽었다가 살아나 계속 싸움. 그 직후에 비는 것은 죽어 있던 시간이므로 이유를 묻지 말고 이것으로 설명한다")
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
        print(f"주의: 증강 기원사가 내 전투에 {'있음' if m['aug'] else '없음'}, 비교한 {len(refs)}곳 중 {aug}곳에 있음. 있는 전투는 피해 일부가 기원사 몫으로 빠져 초당 피해와 피해 비중이 실제보다 낮게 나온다")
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
    own = set(m["names"]) | set(m["buffs"]) | set(m["part"])
    miss = [i for i in label if i not in own and i > 0 and not re.search("[가-힣]", label[i])][:80]
    if miss:
        got = ranks("{gameData{%s}}" % " ".join(f"a{i}:ability(id:{i}){{name}}" for i in sorted(miss)), None)["gameData"]
        label.update({i: got[f"a{i}"]["name"] for i in miss if got.get(f"a{i}") and got[f"a{i}"].get("name")})
    auto = automatic([r["when"] for r in R + [m]])
    main, pct1 = "초당 치유" if w["role"] == "힐러" else "초당 피해", lambda v: f"{v:.1f}%"
    dead = [f"| 💀 {go('죽은 뒤 남은 시간', m['at'] + '&type=deaths')} | **{clock(length - died)}** | 0:00 | 전투의 {100 * (length - died) / length:.0f}% |"] if died else []
    base = [line(main, lambda r: r["sum"][main], man, view, always=True)]
    if w["role"] == "힐러":
        k = "공대 치유 중 내 몫 %"
        base.append(line(k[:-2], lambda r: r["sum"].get(k, 0), pct1, view, always=True))
        for k, show, v2 in (("공대가 받은 초당 피해", man, "&type=damage-taken"), ("힐러 수", lambda v: f"{v:g}명", view)):
            mid = statistics.median(r["sum"].get(k, 0) for r in R)
            near = min(R, key=lambda r: abs(r["sum"].get(k, 0) - mid))
            v = m["sum"][k]
            gap = "같음" if v == mid else f"보통의 {100 * v / max(1, mid):.0f}%"
            base.append(f"| ⬜ {go(k, raid(m, v2))} | **{show(v)}** | {go(show(mid), raid(near, v2))} | {gap} |")
    gear = statistics.median([x["bracketData"] for x, _ in refs if x.get("bracketData")] or [w["ilvl"]])
    tier = [f"| ⬜ 템렙 | **{w['ilvl']:g}** | {gear:g} | {abs(gear - w['ilvl']):g} {'낮음' if w['ilvl'] < gear else '높음'} |"] if abs(gear - w["ilvl"]) >= 4 else []
    pics = dead + base + tier
    press = {label.get(i) for r in R + [m] for i in r["casts"]}      # 남이 걸어준 버프는 그림에 넣지 않는다
    where = {"쉰 시간 %": "&type=casts", "보스와 떨어진 시간 %": "&type=damage-done&ability=1", "끊은 시전 %": "&type=casts", "버린 자원 %": lambda r: "&type=resources" + (f"&spell={100 + r['res']}" if r["res"] else "")}
    bad = lambda k, always=False: line(k[:-2], lambda r: r["sum"].get(k, 0), pct1, where[k], more=True, always=always) if k in m["sum"] else None
    pics += [bad(k) for k in where if m["sum"].get(k, 0) >= 5]
    row_apart = any("보스와 떨어진" in (x or "") for x in pics)
    val = lambda r, k, i: (r[k].get(i, 0) if k == "casts" else r[k].get(i, ("", 0))[1])
    often = lambda i: line(label.get(i, "?") + "(분당)", lambda r: val(r, "casts", i), lambda x: f"{x:.1f}번", f"&type=casts&ability={i}")
    uptime = lambda i, **k: line(label.get(i, "?") + " 유지율", lambda r: val(r, "buffs", i), pct1, f"&type=auras&ability={i}", **k)
    for k, head, floor in (("casts", "분당 시전", .3), ("buffs", "버프 유지율 % (남이 걸어준 것도 섞임)", 8), ("part", "치유 비중 %" if w["role"] == "힐러" else "피해 비중 %", 2)):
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
    if getattr(a, "week", None):      # 종합 분석은 역할마다 볼 것을 정해 두었다
        kind = side(w)
        apart, waste, broke = bad("보스와 떨어진 시간 %", True), bad("버린 자원 %", kind != "원거리 딜러"), bad("끊은 시전 %", True)
        lack.sort(key=lambda i: not often(i))      # 표에 나올 만큼 벌어진 기술부터
        less = often(lack[0]) if lack else None
        weak = min((h for h in hits if h[1]), default=(0, None))[1]
        guard = GUARD.get((w["class"], w["spec"]))
        guard = uptime(guard, always=True) if guard in label else None
        rows = {"탱커": [guard, apart, waste, less], "힐러": base[1:] + [less], "근접 딜러": [base[0], apart, waste, less, weak], "원거리 딜러": [base[0], broke, waste, less, weak]}[kind]
        rows = [r for r in dead + rows + tier if r]
        print(COPY)
        print(a.week)
        print(f"\n**{'가장 아쉬운 킬' if f['kill'] else '가장 오래 간 판'}: {f['name']} {LEVEL[f['difficulty']]}** ({kind}, {clock(length)}{f', {pct:.0f}점' if pct is not None else ''})\n")
        print(table("항목", "나", "보통", "보통을 100%로 봤을 때") + "\n" + "\n".join(rows))
        print("\n🟩 비슷 · 🟨 조금 벌어짐 · 🟥 크게 벌어짐" + (" · ⬜ 내가 바꿀 수 없는 조건" if any("⬜" in r for r in rows) else ""))
        print("\n" + TAP)
        print((cells(swing=True) if m["swing"] else "") or (cells(lack[0]) if lack else "") or cells() or "\n시간대별로는 뒤처진 구간이 없음")
        return
    print(COPY)
    print("표는 아래 줄에서 결론의 근거가 되는 3~5줄만 고른다.\n")
    print(table("항목", "나", "보통", "보통을 100%로 봤을 때"))
    print("\n".join(filter(None, pics)))
    if w["role"] == "힐러":
        print("\n🟩 비슷 · 🟨 조금 벌어짐 · 🟥 크게 벌어짐 · ⬜ 내가 바꿀 수 없는 조건")
    print("\n" + TAP)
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


def by_time(m, R, label, lack):
    """30초마다 시전 수와 버린 자원을 비교한다. 어느 구간에서 뒤처졌는지, 남들도 그때 쉬었는지 본다."""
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
                     + (f" · 버린 자원 {waste(m):.0f}% | {min(w):.0f}~{max(w):.0f}, {statistics.median(w):.0f}%" if m["flow"] else "") + (" · 덜 쓴 것: " + "; ".join(few) if few else ""), s))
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
    print("\n== 대상별 초당 피해 (나 | 비교 최소~최대, 중앙값). 직접 친 것과 함께 맞은 것이 섞여 있음")
    name = {i: n for r in R + [m] for i, (n, _) in r["on"].items()}
    val = lambda r, i: r["on"].get(i, ("", 0))[1]
    rows = [(statistics.median(val(r, i) for r in R), i) for i in name]
    floor, pics = .02 * max(1, m["sum"]["초당 피해"]), []
    for mid, i in sorted(rows, reverse=True)[:6]:
        v = [val(r, i) for r in R]
        if max(mid, val(m, i)) >= floor:
            print(f"{spread(val(m, i), v)} {name[i]}: {man(val(m, i))} | {man(min(v))}~{man(max(v))}, {man(mid)}")
            if val(m, i) > .9 * m["sum"]["초당 피해"] and mid > .9 * statistics.median(r["sum"]["초당 피해"] for r in R):
                continue      # 적이 하나뿐이면 초당 피해와 같은 줄이 된다
            pics.append((val(m, i) / max(1, mid), line(f"{name[i]}에게 준 초당 피해", lambda r: val(r, i), man, lambda r: "&type=damage-done" + (f"&target={r['npc'][i]}" if i in r["npc"] else ""))))
    return pics


def raid_only(p):
    if p["f"]["difficulty"] not in (3, 4, 5):
        raise Stop("비교는 공격대 일반, 영웅, 신화만 됨. 쐐기와 공찾은 fights와 death만 쓸 수 있음")


def mechanic(p, ids, begin, length, me=None):
    """begin(ms)부터 length(ms)까지 그 기술이 공대에 한 일. me를 주면 내가 맞은 횟수도 돌려준다."""
    f, t0 = p["f"], p["f"]["startTime"]
    t1, who = min(f["endTime"], t0 + length), p["who"]
    own = collections.Counter()
    out = {"직접 맞은 횟수": 0, "맞은 뒤 이어진 지속 피해 횟수": 0, "맞은 사람": set(), "디버프 걸림": 0, "가장 높은 중첩": 0, "해제": 0, "차단": 0, "이 기술로 사망": 0}
    some = ",".join(map(str, ids))
    find = json.dumps(f'ability.id in ({some}) or type in ("death","dispel","interrupt")')      # 해제와 차단은 대상 기술로 거를 수 없어 모두 받는다
    for x in events(p["code"], p["fight"], f"dataType:All,filterExpression:{find}", t0 + begin, t1):
        i, on = x.get("abilityGameID"), x.get("targetID")
        if x["type"] == "damage" and i in ids and on in who:
            kind = "맞은 뒤 이어진 지속 피해 횟수" if x.get("tick") else "직접 맞은 횟수"
            out[kind] += 1
            own[kind] += on == me
            own[i] += 1
            out["맞은 사람"].add(on)
        elif x["type"] in ("applydebuff", "applydebuffstack") and i in ids and on in who:
            out["디버프 걸림"] += x["type"] == "applydebuff"
            out["가장 높은 중첩"] = max(out["가장 높은 중첩"], x.get("stack", 1))
        elif x["type"] in ("dispel", "interrupt") and x.get("extraAbilityGameID") in ids:
            out["해제" if x["type"] == "dispel" else "차단"] += 1
        elif x["type"] == "death" and on in who and x.get("killingAbilityGameID") in ids:
            out["이 기술로 사망"] += 1
    out["맞은 사람"] = len(out["맞은 사람"])
    return (out, own) if me else out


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
    m, own = mechanic(p, ids, begin, length, mine(p, [c["name"] for c in characters(a.char)]))
    print(title(p))
    print("기술:", ", ".join(f"{p['names'].get(i, '이 로그에 없음')}({i})" for i in ids))
    print(f"잡은 공대 {len(refs)}곳과 {clock(begin)}부터 {clock(length)}까지 비교 (공대 전체. 우리 | 최소~최대, 중앙값). ▼▲가 없으면 차이로 말하지 않는다")
    for k in m:
        v = [r[k] for r in refs]
        print(f"{spread(m[k], v)} {k}: {m[k]} | {min(v)}~{max(v)}, {statistics.median(v):g}")
    print("비교한 로그:", " ".join(u for u, _ in links))
    print("그중 나(우리 공대 한 사람 평균):", ", ".join(f"{k} {own[k]}번({m[k] / len(p['who']):.1f}번)" for k in ("직접 맞은 횟수", "맞은 뒤 이어진 지속 피해 횟수")))
    times = lambda v: f"{v:g}번"
    hit = max(ids, key=lambda i: own[i])
    took, stuck = f"&type=damage-taken&ability={hit}", f"&type=auras&spells=debuffs&ability={ids[0]}"
    ours = (link(p["code"], p["fight"]), window(f["startTime"], begin, length))
    row = lambda k, show, v, more: versus(k, m[k], [r[k] for r in refs], show, more=more, url=v.join(ours), urls=[v.join(x) for x in links])
    pics = [row("직접 맞은 횟수", times, took, True), row("맞은 사람", lambda v: f"{v:g}명", took, True), row("가장 높은 중첩", lambda v: f"{v:g}중첩", stuck, True),
            row("이 기술로 사망", times, "&type=deaths", True), row("해제", times, "&type=dispels", False), row("차단", times, "&type=interrupts", False)]
    if any(pics):
        print(COPY + "\n")
        print(table("항목 (공대 전체)", "우리", "잡은 공대 보통", "잡은 공대와 비교"))
        print("\n".join(filter(None, pics)))
        print(f"\n항목을 누르면 우리 기록, 보통 값을 누르면 잡은 공대의 기록이 열려요({clock(begin)}~{clock(length)}만).")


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
    s = add("me", cmd_me)
    s.add_argument("pairs", nargs="+", help="<캐릭터> <서버>를 이어 적는다")
    add("forget", cmd_forget).add_argument("name")
    s.add_argument("--region", default="kr")
    s = add("recent", cmd_recent)
    s.add_argument("--n", type=int, default=10)
    s.add_argument("--char")
    s = add("week", cmd_week)
    s.add_argument("--char")
    s = add("fights", cmd_fights)
    s.add_argument("code")
    s.add_argument("--char")
    for n, fn in (("death", cmd_death), ("compare", cmd_compare), ("mechanic", cmd_mechanic)):
        s = add(n, fn)
        s.add_argument("code")
        s.add_argument("fight")
        s.add_argument("--char")
        if n == "death":
            s.add_argument("--sec", type=int, default=12)
        if n == "mechanic":
            s.add_argument("--id", required=True)
            s.add_argument("--from", dest="start", help="비교를 시작할 전투 시각. 예: 3:45")
            s.add_argument("--to", help="비교를 끝낼 전투 시각. 예: 4:30")
    s = add("query", cmd_query)
    s.add_argument("file")
    s.add_argument("--vars", default="{}")
    s.add_argument("--max", type=int, default=6000)
    a = ap.parse_args()
    try:
        a.fn(a)
        finish(a)
        tidy()
    except Spent:
        _did.clear()
        blocked(a)
    except Stop as e:
        sys.exit(str(e))


if __name__ == "__main__":
    main()
