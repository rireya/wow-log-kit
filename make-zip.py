#!/usr/bin/env python3
"""지인에게 줄 압축 파일을 만든다. 사용법: make-zip.py <만들 zip>

공개 저장소(wow-log-kit)에서는 wow-log 폴더를 그대로 넣는다. 원본 저장소의 guide.md는 압축 파일 안에서 CLAUDE.md가 된다. 여기서 CLAUDE.md로 두면 이 저장소에서 작업할 때 섞여 읽힌다.
my/(키와 기록)는 넣지 않는다.
윈도우에는 파이썬이 없으므로 tools/python/에 공식 파이썬을 함께 넣는다. 파이썬 재단이 NuGet에 올린 것에서
wow.py에 필요한 것만 남긴다. 설치하지 않고 그 자리에서 실행된다.
"""
import hashlib, io, os, sys, urllib.request, zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = {"guide.md": "CLAUDE.md", "시작하기.txt": "시작하기.txt", "tools/wow.py": "tools/wow.py",
         "tools/view.html": "tools/view.html", "tools/help.md": "tools/help.md", ".claude/settings.json": ".claude/settings.json", ".claude/agents/deep.md": ".claude/agents/deep.md"}
# 윈도우의 "압축 풀기"는 압축 파일 이름(wow-log)으로 폴더를 하나 더 만든다. 안쪽 이름이 같으면 어느 것을 열지 헷갈린다
FOLDER = "와우로그분석"
PYTHON = "https://api.nuget.org/v3-flatcontainer/python/3.13.17/python.3.13.17.nupkg"
SHA256 = "dce409744b088f94c6e37ba41f8100c384c27e029e843237364c602d30d475e5"
TOP = {"python.exe", "python313.dll", "python3.dll", "vcruntime140.dll", "vcruntime140_1.dll", "LICENSE.txt"}
DLLS = {"_ssl.pyd", "_socket.pyd", "_hashlib.pyd", "_bz2.pyd", "_lzma.pyd", "_queue.pyd", "_decimal.pyd", "_ctypes.pyd", "select.pyd", "unicodedata.pyd",
        "libssl-3.dll", "libcrypto-3.dll", "libffi-8.dll"}
SKIP = {"ensurepip", "site-packages", "venv", "pydoc_data", "asyncio", "multiprocessing", "xml", "unittest", "_pyrepl", "idlelib", "test", "tkinter",
        "turtledemo", "lib2to3", "sqlite3", "dbm", "curses", "wsgiref", "xmlrpc", "__pycache__"}
# 다른 파이썬이 깔려 있어도 섞이지 않게 찾는 곳을 이 폴더로 고정한다
PATHS = "Lib\r\nDLLs\r\n.\r\n"


def python():
    with urllib.request.urlopen(PYTHON, timeout=120) as r:
        data = r.read()
    if hashlib.sha256(data).hexdigest() != SHA256:
        sys.exit("받은 파이썬이 확인해 둔 것과 다름. 넣지 않음")
    src = zipfile.ZipFile(io.BytesIO(data))
    for i in src.infolist():
        part = i.filename.split("/")
        if part[0] != "tools" or i.is_dir():
            continue
        if (len(part) == 2 and part[1] in TOP) or (part[1] == "DLLs" and part[-1] in DLLS) or (part[1] == "Lib" and not SKIP & set(part[2:])):
            yield "/".join(part[1:]), src.read(i)
    yield "python313._pth", PATHS.encode()


def files():
    """폴더에 들어갈 파일과 내용. 지인 PC에 놓이는 그대로다."""
    ready = os.path.join(HERE, "wow-log")
    if os.path.isdir(ready):
        for at, _, names in os.walk(ready):
            for n in sorted(names):
                with open(os.path.join(at, n), "rb") as f:
                    yield os.path.relpath(os.path.join(at, n), ready).replace(os.sep, "/"), f.read()
        return
    for src, dst in FILES.items():
        with open(os.path.join(HERE, src), encoding="utf-8") as f:
            text = f.read()
        if src == "guide.md":      # 용어집(terms.md)은 지침 맨 아래에 붙여 넣는다
            with open(os.path.join(HERE, "terms.md"), encoding="utf-8") as f:
                text = text.rstrip() + "\n\n" + f.read()
        # 메모장이 글자와 줄바꿈을 제대로 읽게 한다
        yield dst, text.replace("\n", "\r\n").encode("utf-8-sig") if dst.endswith(".txt") else text.encode("utf-8")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    with zipfile.ZipFile(sys.argv[1], "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in files():
            z.writestr(FOLDER + "/" + name, data)
        for name, data in python():
            z.writestr(FOLDER + "/tools/python/" + name, data)
    print(sys.argv[1])
