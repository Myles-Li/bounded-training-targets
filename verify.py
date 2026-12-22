"""Verify the archived files. Additional local files such as new runs are ignored."""
from pathlib import Path
import hashlib
base=Path(__file__).resolve().parent
rows=(base/'SHA256SUMS').read_text(encoding="utf8").splitlines()
for row in rows:
    sha,name=row.split('  ',1)
    assert Path(name).name==name
    if hashlib.sha256((base/name).read_bytes()).hexdigest()!=sha:raise ValueError(name)
print("Verified",len(rows),"files")
