"""Fetch the pinned upstream JMLR style without replacing any local copy."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

from build import STYLE_SHA, STYLE_URL, verify_style


def main():
    folder = Path(__file__).resolve().parent
    path = folder / "jmlr2e.sty"
    if not path.exists():
        with urlopen(STYLE_URL, timeout=45) as response:
            data = response.read()
        if sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Upstream SHA-256 mismatch. No file was written.")
        with path.open("xb") as out:
            out.write(data)
    verify_style(folder)
    print("Verified jmlr2e.sty", STYLE_SHA)


if __name__ == "__main__":
    main()
