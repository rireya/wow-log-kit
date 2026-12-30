# 명령이 실행되지 않을 때

윈도우는 필요한 프로그램이 `tools/python/`에 들어 있어 따로 설치할 것이 없다. 맥은 `python3 tools/wow.py start`로 실행한다.

`tools/python/python.exe`가 없거나 막히면 이 순서로 한다. 사용자에게는 "분석 도구가 실행되지 않아 다른 방법을 써 볼게요"라고만 말한다.

1. 압축을 풀지 않고 zip 안에서 열었거나 일부만 풀었을 수 있다. 압축을 다시 풀고 그 폴더를 열게 한다.
2. 그래도 안 되면 `python tools/wow.py start`, `py -3 tools/wow.py start` 순서로 해 본다. 되는 쪽을 계속 쓴다.
3. 안 되면 "분석 도구가 쓰는 파이썬이라는 무료 프로그램을 설치할게요. 괜찮을까요?"라고 묻고, 좋다고 하면 `winget install --id Python.Python.3.13 --exact --accept-package-agreements --accept-source-agreements`로 설치한다. 설치한 뒤에는 클로드 앱을 완전히 껐다가 켜고, 이 폴더에서 아무 말이나 하게 한다.
