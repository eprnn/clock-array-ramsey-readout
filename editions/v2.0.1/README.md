# Which observable acquires the collective clock-array timescale? Comment on arXiv:2611.08313v1

**Edition v2.0.1.** This typesetting patch aligns the first-page AI disclosure notice with the abstract. It keeps the research and replay instructions from v2.0.0. Historical links in the guide identify their original editions.

[GitHub release](https://github.com/eprnn/clock-array-ramsey-readout/releases/tag/v2.0.1) · [alphaXiv](https://www.alphaxiv.org/abs/2611.clock-array-ramsey-readoutv3) · [Earlier edition](https://github.com/eprnn/clock-array-ramsey-readout/releases/tag/v2.0.0)

# Which observable acquires the collective clock-array timescale?

A technical Comment by **Erno Pirinen** on the nuclear-clock interferometry proposal by Germain Tobar, Markus Aspelmeyer and Magdalena Zych. It addresses the unconditioned single-clock state in their Eqs. (23)–(24), which use a product preparation. Their Appendix E uses a separate entangled preparation and collective decoding. [Original proposal, arXiv:2611.08313v1](https://arxiv.org/html/2611.08313v1)

In the proposal's stationary-source, independent-clock model, tracing out the source leaves each specified clock in an equal mixture of its own two branch states. Adding spectator clocks at fixed local dynamics leaves this state unchanged. The particle fringe retains the product of all branch overlaps. Under calibrated, lossless Ramsey readout, the parity of the full array's dark count follows the same product. The nearest clock's ideal contrast loss at the quoted hold is about $6.61\times10^{-20}$. These are model predictions for specified observables.

- [Earlier preprint on alphaXiv](https://www.alphaxiv.org/abs/2611.clock-array-ramsey-readout)
- [Pinned source of the numerical and Lean replay](https://github.com/eprnn/clock-array-ramsey-readout/tree/3e627b950fb552dcbe84555008536f4638adafb8)
- [Comment PDF](clock-array-ramsey-readout.pdf)
- [LaTeX source](clock-array-ramsey-readout.tex)
- [Supplementary derivations](supplement/PROOFS.md)
- [Example reproducibility output](supplement/expected-output.txt)

## Reproduce the results

From the extracted reproduction directory, replay in the pinned environment. The artifact versions below were tested with CPython 3.12.7. Installing dependencies may fetch wheels. The replay itself uses bundled inputs.

```bash
sha256sum -c SHA256SUMS
python3.12 -m venv .venv
.venv/bin/python -m pip install -r supplement/requirements-tested.txt
.venv/bin/python -B supplement/reproduce.py > replay.txt
cmp supplement/expected-output.txt replay.txt
```

The script checks exact one- and two-clock traces as spectator clocks are added, verifies both port probabilities and parity with rational arithmetic, and repeats the traces for complex branch states with explicit local motion. It checks the equatorial measurement equivalence on 2,240 joint outcome cells. It then verifies the published numerical roundings and evaluates the analytic finite-lattice enclosure at 85 decimal digits. The pinned check uses NumPy 2.5.5 and mpmath 1.4.1. [Supported dependency ranges](supplement/requirements.txt)

This editorial revision uses the bundled `research-paper.sty` with the standard A4, 11-point article class. Build in a separate output directory with Tectonic 0.17.0.

```bash
mkdir -p rebuilt
SOURCE_DATE_EPOCH=1796032800 tectonic --outdir rebuilt clock-array-ramsey-readout.tex
cmp clock-array-ramsey-readout.pdf rebuilt/clock-array-ramsey-readout.pdf
```

Tectonic may fetch its TeX bundle on first use. Add `--only-cached` when the bundle is already installed. PDF bytes can vary with TeX or font bundle versions. Compare `pdftotext -layout` output when using a different build environment.

## Formal proof coverage

Lean checks the reduced state of a tagged clock with any finite set of normalized spectators. It also checks the joint distribution of the source port and the dark-clock count for a lossless, phase-aligned Ramsey measurement. The proof covers both port probabilities, the parity moment, and the tagged dark outcome for an arbitrary source analyzer phase. It counts every preparation and specifies when conditioning on a port is defined. The continuous-position extension and numerical geometry estimates have separate analytic and numerical support. [Theorems, assumptions and build instructions](lean/README.md)

## Contributions and review

Erno Pirinen directed the broader research program and is responsible for this Comment. OpenAI Codex (Astra) drafted and integrated the analysis and manuscript and prepared the reproducibility files. Separate Codex reviews independently derived and attempted to falsify the result. An AI reviewer (Neon) proposed the question and reviewed the result and its publication scope. Anthropic Claude (Opus) independently checked reported values. Verification included independent AI derivations, exact arithmetic for the Born probabilities, numerical replay of the scale estimates and Lean checks of the finite-basis trace and port/parity laws. Codex assisted with LaTeX formatting for this revision. This edition has not undergone external peer review.
