# Bounded training targets for hidden permutations

[Read the paper](paper.pdf) · [Lean coverage](FORMAL.md) · [Reproduce the results](#reproduce-from-this-directory) · [License terms](#attribution-and-licenses)

A program reorders rows before the new data arrive. Can a training label that describes how the input and output are related teach the rule better than predicting the output? This project separates **how many bits the predictor receives**, **how much input the encoder reads**, and **what a trained network can actually do**.

Suppose ten rows contain five plus signs and five minus signs. A predictor knows the permutation and receives one bit about the input. The best bit for predicting the normalized output column gives a squared-error reduction of **1/9** over seeing just the bit. A different training label can reach **2/9**. Read two signs, send whether they agree, and multiply the output label by the first sign. That first sign never goes to the predictor. Counting input reads makes the extra cost visible.

The theory assumes a uniform balanced column and an independent uniform permutation. A label can be any Euclidean vector computed from one input-output pair, with norm at most one on every pair. The input encoder and label never see the permutation itself.

* **Theorems 1 and 4.** At the same bit budget, optimizing the label improves on direct prediction by at most a universal constant divided by the number of rows. The one-bit example generalizes to all even lengths of at least six and makes the order sharp. The finite comparison combines Johnson spectra and a row-by-row norm constraint. A concentration bound on the balanced slice matches both optima to a common finite-length curve. The binary rate-distortion curve and polynomial recurrence have classical sources.
* **Theorem 7.** For even lengths of at least six, an encoder that reads $r$ out of $n$ rows adaptively, with $1 \le r < n$, has gain at most $r/(n-1)$. This holds with unlimited message size. Sending the raw observations achieves it.

**Learning experiment.** A small network must learn the rule on a separate distribution of programs. At 1,200 updates, full-input cross-entropy solved all eight new columns on 38.75% of held-out program instances, compared with 33.94% for no-hint product regression. These are means over six seeds on one panel of 600 instances. Two three-bit methods reversed order at a common learning rate. The theory does not guarantee a training or language-model improvement.

## Contents

* [English manuscript](paper.pdf), [LaTeX source](paper.tex), [build instructions](BUILD.md), [rate plot](curve.pdf) and [plot generator](figure.py).
* [Finite checks](checks.py) and [expected output](checks.txt). The exhaustive six-row check is an integer calculation. The direct permutation matrix comparisons are numerical.
* [Independent swap check](swap_check.py) and [expected output](swap_check.txt). It reconstructs the projectors by applying every transposition to the slice. Exact rational computations cover 600 restricted kernels at even lengths from four to twelve without using the polynomial recurrence. The four-row case includes the no-message exception.
* [Lean inventory](FORMAL.md), [spectral proof](Spectrum.lean), [finite certificate proof](Hints.lean) and [replay output](lean.txt). The formalization is partial.
* [Experiment](train.py), [sensitivity](sensitivity.py), [metrics](results.txt) and [independent audit](audit.py). The JSON Lines files hold per-run times, metrics, configuration and error examples. Inputs are generated locally. No corpora or trained weights are needed.

## Reproduce from this directory

Use a Python environment with NumPy 2.3.2 for the finite checks. The summary and independent swap check use only the Python standard library. Keep assertions enabled. The audit and training also need PyTorch 2.8.0 (tested on CPU with Python 3.13.7). Commands assume a UTF-8 shell. The verification script checks the archived files before rebuilding anything.

~~~sh
python -B verify.py
python -B report.py
python -B swap_check.py
python -B checks.py
python -B audit.py
~~~

The last command reinterprets the programs from the row features, checks every stored failure example against the inputs, recalculates Table 2, verifies the two three-bit books and exhausts the 15-coordinate construction. Minor last-digit differences in floating-point checks can depend on the platform.

For Lean, use the version in lean-toolchain and the exact dependency in lakefile.toml. In a fresh Lake project directory with these files, install dependencies and their caches once. If using a matching prepared environment, run its lake env with the absolute path of verify.sh. Bash is used only to set the search path and run the checks.

~~~sh
lake update
lake exe cache get
lake env bash verify.sh
~~~

The script writes compiler outputs into build-hints by default. Each module can also be checked without replay via lake env lean -j2 Spectrum.lean or lake env lean -j2 Hints.lean. See [scope and assumptions](FORMAL.md).

## Training and measurements

For a smoke test use the first command. For all 154 measured runs, run the remaining commands in order, preserving the archived data. To regenerate the full report in a separate directory, copy report.py there and give the three new output files the original names.

~~~sh
python -B train.py --stage check --steps 30 --cut 0 > smoke.jsonl
python -B train.py --stage tune > new-tune.jsonl
python -B train.py --stage test --tuned new-tune.jsonl > new-test.jsonl
python -B sensitivity.py > new-sensitivity.jsonl
~~~

Sensitivity assumes the original development choices. If new choices differ, check all arms at the common rate before interpreting it. To repeat one complete fitted model on its original panel, run Python in this directory.

~~~python
from train import panel, held, run
x = run(713, "ce", .004, 1200, 32, panel(held, 600, 3701), 8.)
print(x["final"]["metrics"][0])
~~~

Each run contains final and cut entries. The latter uses the last saved multiple of 25 updates within eight training seconds. Metrics rows cover all, overwrite and permutation-only programs. Each row gives mean source accuracy, strict routing on the first column, strict routing on all eight, average exact balanced column, all six balanced, both skewed, all eight and identical predicted routing across all columns. Indices in examples start at zero. Setup includes codebook training. Generation includes the interpreter for the synthetic data. Target time includes hint formation and objective evaluation. Elapsed includes setup, generation, forward pass, loss, backward pass and optimizer updates. Wall time also includes checkpoint copies and evaluations. Test-time map computation is reused for the eight columns except in the joint model. Timing depends on hardware and concurrent work. The experiment tests composition with a built-in matrix product. An available interpreter already solves the task.

## Build the article

The [LaTeX source](paper.tex) uses the official JMLR preprint style. The PDF is an independent preprint. In a fresh copy, install Tectonic on PATH and use Python 3.11 or later. The plot is included.

~~~sh
python -m pip install -r requirements.txt
python -B fetch_style.py
python -B build.py
python -B check_pdf.py
~~~

See [build details](BUILD.md) for the pinned upstream style, its checksum and the optional figure build. The [previous Typst source](paper.typ) is preserved for existing links. Use the [v1.0.1 tree](https://github.com/Myles-Li/bounded-training-targets/tree/v1.0.1) for that source's matching PDF, plot and build procedure.

## Attribution and licenses

Version 1.0.2, December 2026. The project involved substantial AI assistance in derivations, implementation, checks and writing. Cite *How much can a training target reveal about a hidden permutation?*, version 1.0.2, [original repository](https://github.com/Myles-Li/bounded-training-targets). Retain applicable notices and describe changes. The manuscript omits an author line.

* Original Python, Lean and shell sources, executable examples, lakefile.toml, lean-toolchain and Git configuration files in the repository root use the [MIT License](LICENSE). Retain its notice.
* Original article, LaTeX and Typst manuscripts, figure, documentation, descriptive text and the original synthetic records and reports where rights apply use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Factual measurements carry no additional restrictions imposed by this project.
* The build and PDF checking helpers and blank starter are based on the AI4Math preprint kit. Retain its [MIT notice](STYLE-LICENSE). The official JMLR style is obtained separately from the [pinned upstream source](BUILD.md) and retains its own notices.
* Third-party publications are linked. Tools, tool messages, dependencies, fonts and embedded subsets retain their own terms. The rate plot embeds a subset of [Bitstream Vera](VERA-LICENSE.txt). For the previous edition see the [Typst asset notices](https://github.com/typst/typst-assets/blob/main/NOTICE) and [Libertinus](https://github.com/alerque/libertinus). No third-party toolchains, datasets or weights are distributed. The manifest is an integrity index.
