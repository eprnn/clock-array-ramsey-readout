import ClockPorts
import ClockArray

set_option autoImplicit false
open scoped BigOperators ComplexConjugate
open ClockArray ClockPorts

namespace ClockBranchRead
noncomputable section

variable {T J : Type*} [Fintype T] [Fintype J] [DecidableEq J]
variable {B : J → Type*} [∀ j, Fintype (B j)]
variable (tag : Bool → Ket T) (spec : Bool → (j : J) → Ket (B j))

def coherence : Matrix T T ℂ := fun i k =>
  dyad (tag false) (tag true) i k * ∏ j, overlap (spec true j) (spec false j)

private theorem overlap_conj {T : Type*} [Fintype T] (u v : Ket T) :
    star (overlap u v) = overlap v u := by
  simp only [overlap, star_sum, star_mul, star_star]

omit [Fintype T] in
/-- The actual tagged state after tracing out the spectators has the blocks used by
the general analyzer theorem. The product can include complex motional overlaps. -/
theorem reduced_eq_blocks
    (h : ∀ b j, overlap (spec b j) (spec b j) = 1) :
    reducedPathTag tag (fun b => productKet (spec b)) =
      blocks (dyad (tag false) (tag false)) (dyad (tag true) (tag true))
        (coherence tag spec) := by
  ext ⟨b,i⟩ ⟨c,k⟩
  cases b <;> cases c <;> simp only [path_tag_entry, product_overlap, blocks, coherence]
  · simp [h]
  · ring
  · simp only [map_mul, map_prod, overlap_conj, dyad, starRingEnd_apply, star_star]
    ring
  · simp [h]

omit [DecidableEq J] in
theorem trace_coherence : (coherence tag spec).trace =
    overlap (tag true) (tag false) * ∏ j, overlap (spec true j) (spec false j) := by
  unfold coherence Matrix.trace
  simp only [Matrix.diag_apply, ← Finset.sum_mul, dyad, overlap]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem trace_dyad_eq (u : Ket T) : (dyad u u).trace = overlap u u := by
  unfold Matrix.trace overlap dyad
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Source-port law per preparation from the actual finite product-branch state. -/
theorem reduced_port_weight
    (ht : ∀ b, overlap (tag b) (tag b) = 1)
    (hs : ∀ b j, overlap (spec b j) (spec b j) = 1)
    (z : ℂ) (hz : conj z * z = 1) (s : Bool) :
    weight (readPort z s (reducedPathTag tag (fun b => productKet (spec b)))) =
      (1 + RamseyParity.sign s *
        (z * (overlap (tag true) (tag false) *
          ∏ j, overlap (spec true j) (spec false j))).re) / 2 := by
  rw [reduced_eq_blocks tag spec hs, weight, port_weight _ _ _
    ((trace_dyad_eq _).trans (ht false)) ((trace_dyad_eq _).trans (ht true)) z hz s,
    trace_coherence tag spec]

#print axioms reduced_eq_blocks
#print axioms trace_coherence
#print axioms reduced_port_weight
end
end ClockBranchRead
