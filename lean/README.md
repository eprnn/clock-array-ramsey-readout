# Clock-array readout in Lean

The proof models each ket by complex amplitudes in a finite orthonormal basis. The joint two-path state is a balanced dyad whose path index selects the tag and spectator branch kets. Partial traces are explicit sums of diagonal matrix entries.

- `path_tag_entry` identifies every reduced source–tag block. In a diagonal block the spectator factor is its squared branch norm. In an off-diagonal block it is the overlap between the different spectator branches.
- `product_overlap` and `off_diagonal_product` identify the latter factor as a product of site overlaps. The index type is any finite set of sites, including the empty set, and local finite basis types can differ.
- `unconditional_tag_product` proves that normalized spectator sites cancel when the two source paths are traced out. The full tagged matrix is the equal mixture of the two branch-local tag dyads. It remains unchanged across different spectator arrays with the same tag branch kets.
- `trace_tag_motion` also traces out the tag's local motion. `source_entry` gives the source's remaining coherence when the tag is traced out as well. `balanced_state_trace_one` checks unit trace for normalized full branches.

The physical premises are stationary orthogonal paths during the hold and conditional factorization between the retained tag and the spectators. The branch kets can encode arbitrary local internal and motional dynamics consistent with those premises. The formal result covers the partial-trace claim of the clock-array Comment. The separate Ramsey module proves the joint source-port and count law, including count parity at an aligned source phase. It takes the site angles as inputs. The static continuous-position extension, geometry bounds and lifetime calculations have analytic and numerical support. [Ramsey assumptions, theorems and replay](RAMSEY-PARITY.md)

## Source ports and the tagged clock

For an arbitrary analyzer phase, `ClockPorts.port_block_entry` derives the subnormalized clock matrix for a physical projection onto either balanced source port. `readPort_positive` and `conditional_density` verify positivity and positive-weight normalization. Summing the two joint outcome weights gives the unconditioned tag readout. `ClockBranchRead.reduced_port_weight` starts from the balanced branch state, traces out the spectator kets, and proves the complex product-overlap fringe. For the midpoint Ramsey basis, `ClockTagged` fixes the selected clock to dark and sums all outcomes at the other sites, allowing arbitrary source phase. All probabilities count each initial preparation. [Source-port proof](ClockPorts.lean) · [Branch-state derivation](ClockBranchRead.lean) · [Tagged readout](ClockTagged.lean) · [Kernel checks](PORT-CHECKED.txt)

## Replay

Install Elan, then run these commands from the directory containing this README. The toolchain file pins Lean 4.24.0. Lake pins Mathlib to revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. [Elan installation](https://github.com/leanprover/elan), [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0), [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).

```sh
lake update
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Star.BigOperators Mathlib.Data.Complex.Basic Mathlib.Data.Matrix.Basic Mathlib.Tactic.Ring
lake --wfail build
lake env lean --trust=0 ClockArray.lean
lake env lean --trust=0 RamseyParity.lean
```

The default build checks all five modules. The final commands print the kernel axiom dependencies for each exported theorem. [Checked output](CHECKED.txt) records the Lean release and dependencies observed in the local check. Every theorem uses only Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
