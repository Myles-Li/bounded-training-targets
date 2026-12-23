# Rebuild the preprint

The source loads the [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with its preprint option. This is an independent manuscript. The style does not imply submission, acceptance or endorsement.

Use the unmodified [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) in the same directory as the main source. The repository omits the style file. Run the fetch command below or download it directly from that pinned URL. Preserve LF line endings. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The upstream file retains its own notices. The MIT terms in STYLE-LICENSE apply to the local helper scripts and blank starter only.

The tested engine is Tectonic 0.17.0. Install Tectonic on PATH and use Python 3.11 or newer. Run the following commands in a fresh copy of the manuscript directory. The integrity check covers the shipped files before local rebuilding.

~~~sh
python -B verify.py
python -m pip install -r requirements.txt
python -B fetch_style.py
python -B build.py
python -B check_pdf.py
~~~

The fetch script checks the style hash before writing a new file. It leaves any existing file untouched. Tectonic downloads missing TeX resources on first use. To work offline, provide the exact style file and run `python -B build.py --cached` with a populated cache. The build uses a fixed default SOURCE_DATE_EPOCH and temporary directories. A failed build leaves the current PDF intact. TeX and font versions can affect the PDF bytes. Check diagnostics and inspect each page, including formulas, captions and page breaks. The PDF checker covers common layout and metadata problems. It cannot establish mathematical correctness.

## Rate plot

The included [curve.pdf](curve.pdf) suffices for the article. To regenerate it before compiling, use the following commands. ReportLab supplies the embedded Bitstream Vera font. Its [license](VERA-LICENSE.txt) accompanies the plot.

~~~sh
python -m pip install reportlab==4.4.9
python -B figure.py
~~~

The curve uses the same 400 segments, entropy formula, scales and labels as the previous edition. Only the label font and its embedding changed. The two published tables are in [paper.tex](paper.tex). The [experiment audit](audit.py) reads Table 2 directly from this source. See [reproduction commands](README.md#reproduce-from-this-directory) for its separate requirements.
