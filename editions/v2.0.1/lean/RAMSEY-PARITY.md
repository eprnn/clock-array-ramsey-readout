# Finite Ramsey count parity in Lean

For the calibrated, lossless midpoint readout, each site has a real differential half-angle $a_j$. The left energy-basis vector is $(e^{-ia_j/2},e^{ia_j/2})/\sqrt{2}$ in the symmetric phase convention. The right branch swaps the two coefficients. The local bright and dark readouts are the two balanced midpoint projections. The source analyzer uses its aligned plus and minus ports.

The proof defines the actual local and source projection amplitudes with their normalization factors. It computes the Born probabilities over any finite site type, with arbitrary site angles.

- `local_projection` and `joint_projection` connect the two-component ket and analyzer coefficients to the local and source amplitudes. `local_right` derives one relative minus sign for a dark result. `local_born` and `site_dark_cos` identify $d_j=\sin^2(a_j/2)=(1-\cos a_j)/2$.
- `joint_born` gives the entire joint law per preparation. For a dark-bit string $b$ with $k=\sum_j b_j$, its joint weight in port $s$ equals $\prod_j d_j^{b_j}(1-d_j)^{1-b_j}$ when $s=(-1)^k$ and is zero otherwise. `joint_count_parity` gives the corresponding law after summing over all strings of size $k$.
- `sum_ports` joins both outcomes and recovers the product Bernoulli law for the bits. `joint_normalized` proves total weight one.
- `parity_moment` proves $\mathbb E[(-1)^k]=\prod_j\cos a_j$. `port_weight` proves each actual port probability $p_s=(1+s\prod_j\cos a_j)/2$. The odd-count event has the minus-port weight by `odd_count_weight`. For a port of positive weight the conditional count distribution is the joint count law divided by $p_s$. The formal joint law includes ports with zero weight.

The premises are balanced coherent source preparation, product clock branches, ideal lossless midpoint readout at every site, and a compensated relative source phase. The theorem quantifies over arbitrary real $a_j$. It does not calculate the gravitational phase, prove a geometry estimate, model loss or drift, or address alternative measurement bases and entanglement tests. It concerns the finite ideal readout in the clock-array Comment.

## Replay

With Elan installed, run from this directory. The toolchain file pins Lean 4.24.0. Lake pins Mathlib to revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. [Elan](https://github.com/leanprover/elan), [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.24.0), [Mathlib source](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).

```sh
lake update
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Ring.Parity Mathlib.Analysis.Complex.Trigonometric Mathlib.Data.Real.Sqrt Mathlib.Tactic.Ring
lake env lean RamseyParity.lean
```

The final command checks the source and reports the axiom dependencies. [Checked output](RAMSEY-CHECKED.txt) records the local compiler version and dependencies.
