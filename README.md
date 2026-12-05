# Which observable acquires the collective clock-array timescale? Comment on arXiv:2611.08313v1

<!-- manuscript-edition:start -->
**Edition v2.0.1.** The first-page AI disclosure notice now aligns with the abstract. The scientific content is unchanged.

[Current PDF](clock-array-ramsey-readout.pdf) · [Editable source](editions/v2.0.1/clock-array-ramsey-readout.tex) · [Reproduction guide](editions/v2.0.1/README.md)

[GitHub release](https://github.com/eprnn/clock-array-ramsey-readout/releases/tag/v2.0.1) · [alphaXiv](https://www.alphaxiv.org/abs/2611.clock-array-ramsey-readoutv3) · [Earlier edition](https://github.com/eprnn/clock-array-ramsey-readout/releases/tag/v2.0.0) · [Zenodo](https://doi.org/10.5281/zenodo.24695930)
<!-- manuscript-edition:end -->

A technical Comment by **Erno Pirinen** on the nuclear-clock interferometry proposal by Germain Tobar, Markus Aspelmeyer and Magdalena Zych. [Original proposal, arXiv:2611.08313v1](https://arxiv.org/html/2611.08313v1)

In the proposal's stationary-source, independent-clock model, tracing out the source leaves each specified clock in an equal mixture of its own two branch states. Adding spectator clocks at fixed local dynamics leaves this state unchanged. The particle fringe retains the product of all branch overlaps. Under calibrated, lossless Ramsey readout, the parity of the full array's dark count follows the same product. The nearest clock's ideal contrast loss at the quoted hold is about $6.61\times10^{-20}$. These are model predictions for specified observables.

![Two-panel comic strip titled "Alice, Bob & Friends: Clock-Array Ramsey Readout": Panel 1 (SINGLE CLOCK) shows CLOCK 1 beside two SPECTATOR CLOCKS and a monitor reading Clock 1 loss approx 6.61 x 10^-20 while Referee #2 asks whether spectator clocks speed up a single clock's decay and Bob replies that tracing out the source leaves each single clock's local state unchanged; Panel 2 (FULL-ARRAY PARITY) shows all clocks cabled to a monitor reading FULL-ARRAY PARITY = Product of all branch overlaps alongside Alice, Peggy, and Victor (holding a certified checkmark clipboard) explaining that the collective product lives in the particle fringe and full-array dark-count parity.](comic/clock-array-ramsey-readout.png)

*AI-generated illustration of the result (not part of the paper) — see [Edition v2.0.1](https://github.com/eprnn/clock-array-ramsey-readout/releases/tag/v2.0.1) and [Zenodo](https://doi.org/10.5281/zenodo.24695930).*

- [Preprint on alphaXiv](https://www.alphaxiv.org/abs/2611.clock-array-ramsey-readoutv3)
- [Comment PDF](clock-array-ramsey-readout.pdf)
- [LaTeX source](clock-array-ramsey-readout.tex)
- [Supplementary derivations](supplement/PROOFS.md)
- [Example reproducibility output](supplement/expected-output.txt)

## Reproduce the results

Use Python 3.10 or later. From the directory containing this README, in a fresh Python environment:

```bash
python -m pip install -r supplement/requirements.txt
python supplement/reproduce.py
```

The script checks exact one- and two-clock traces as spectator clocks are added, verifies both port probabilities and parity with rational arithmetic, and repeats the traces for complex branch states with explicit local motion. It checks the equatorial measurement equivalence on 2,240 joint outcome cells. It then verifies the published numerical roundings and evaluates the analytic finite-lattice enclosure at 85 decimal digits. The cube quadrature, finite rectangular lattice and one-lifetime benchmark use the assumptions stated in the Comment. Numerical roundoff can vary across platforms. Tested with Python 3.12.7, NumPy 2.5.5 and mpmath 1.4.1.

Build the PDF with `tectonic clock-array-ramsey-readout.tex`, or run `pdflatex` twice on the same file to resolve equations and citations.

## Formal proof coverage

Lean checks the reduced state of a tagged clock with any finite set of normalized spectators. It also checks the joint distribution of the source port and the dark-clock count for a lossless, phase-aligned Ramsey measurement. The proof covers both port probabilities, the parity moment, and the tagged dark outcome for an arbitrary source analyzer phase. It counts every preparation and specifies when conditioning on a port is defined. The continuous-position extension and numerical geometry estimates have separate analytic and numerical support. [Theorems, assumptions and build instructions](lean/README.md)

## Contributions and review

Erno Pirinen directed the broader research program and is responsible for this Comment. OpenAI Codex (Astra) drafted and integrated the analysis and manuscript. Separate Codex reviewers independently derived the result and attempted to falsify it. A separate AI reviewer (Mesh Neon) proposed the question and reviewed the result and publication scope. Codex prepared the reproducibility files. Anthropic Claude (Opus) independently checked the reported values in its manuscript review. External human specialist review is pending.
