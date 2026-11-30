import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

namespace ClockArray

noncomputable section

/-- A ket represented by its coefficients in a finite orthonormal basis. -/
abbrev Ket (B : Type*) := B → ℂ

/-- The linear-algebra convention is conjugate-linear in `bra`. -/
def overlap {B : Type*} [Fintype B] (bra ket : Ket B) : ℂ :=
  ∑ i, star (bra i) * ket i

def dyad {B : Type*} (left right : Ket B) : Matrix B B ℂ :=
  fun i j => left i * star (right j)

/-- Partial trace over the right tensor factor, taken by summing diagonal entries. -/
def traceRight {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun i j => ∑ k : B, ρ (i, k) (j, k)

/-- The path index is false for left and true for right. Each path selects its
own tag ket and spectator ket. The two path basis vectors are orthogonal. -/
def branchKet {Tag Spectator : Type*} (tag : Bool → Ket Tag)
    (spectator : Bool → Ket Spectator) : Ket ((Bool × Tag) × Spectator) :=
  fun x => tag x.1.1 x.1.2 * spectator x.1.1 x.2

/-- The balanced two-path density operator. The prefactor is the squared
amplitude of either path in the balanced superposition. -/
def balancedState {Tag Spectator : Type*} (tag : Bool → Ket Tag)
    (spectator : Bool → Ket Spectator) : Matrix ((Bool × Tag) × Spectator)
      ((Bool × Tag) × Spectator) ℂ :=
  fun x y => (1 / 2 : ℂ) * dyad (branchKet tag spectator) (branchKet tag spectator) x y

def reducedPathTag {Tag Spectator : Type*} [Fintype Spectator]
    (tag : Bool → Ket Tag) (spectator : Bool → Ket Spectator) :
    Matrix (Bool × Tag) (Bool × Tag) ℂ :=
  traceRight (balancedState tag spectator)

/-- For every path block the spectator trace is the corresponding overlap.
The theorem applies also if the spectator kets are internally entangled. -/
theorem path_tag_entry {Tag Spectator : Type*} [Fintype Spectator]
    (tag : Bool → Ket Tag) (spectator : Bool → Ket Spectator) (b c : Bool) (i j : Tag) :
    reducedPathTag tag spectator (b, i) (c, j) =
      (1 / 2 : ℂ) * dyad (tag b) (tag c) i j * overlap (spectator c) (spectator b) := by
  simp only [reducedPathTag, traceRight, balancedState, dyad, branchKet, overlap,
    star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- When the tag is traced out as well, its own overlap joins the spectator
overlap in the source density matrix. -/
theorem source_entry {Tag Spectator : Type*} [Fintype Tag] [Fintype Spectator]
    (tag : Bool → Ket Tag) (spectator : Bool → Ket Spectator) (b c : Bool) :
    traceRight (reducedPathTag tag spectator) b c =
      (1 / 2 : ℂ) * overlap (tag c) (tag b) * overlap (spectator c) (spectator b) := by
  change (∑ k : Tag, reducedPathTag tag spectator (b, k) (c, k)) = _
  simp only [path_tag_entry, dyad, overlap]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : (∑ k : Tag, tag b k * star (tag c k)) =
      ∑ k : Tag, star (tag c k) * tag b k := by
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [hsum]

/-- Normalized tag and spectator branches make the balanced state unit trace. -/
theorem balanced_state_trace_one {Tag Spectator : Type*} [Fintype Tag] [Fintype Spectator]
    (tag : Bool → Ket Tag) (spectator : Bool → Ket Spectator)
    (htag : ∀ b, overlap (tag b) (tag b) = 1)
    (hspec : ∀ b, overlap (spectator b) (spectator b) = 1) :
    (∑ k : (Bool × Tag) × Spectator, balancedState tag spectator k k) = 1 := by
  rw [Fintype.sum_prod_type]
  change (∑ k : Bool × Tag, reducedPathTag tag spectator k k) = 1
  rw [Fintype.sum_prod_type]
  change (∑ b : Bool, traceRight (reducedPathTag tag spectator) b b) = 1
  norm_num [source_entry, htag, hspec, Fintype.sum_bool]

/-- Trace out the orthogonal source paths. Only the two diagonal path blocks enter. -/
def tracePath {Tag : Type*} (ρ : Matrix (Bool × Tag) (Bool × Tag) ℂ) : Matrix Tag Tag ℂ :=
  fun i j => ∑ b : Bool, ρ (b, i) (b, j)

def tagMixture {Tag : Type*} (tag : Bool → Ket Tag) : Matrix Tag Tag ℂ :=
  fun i j => (dyad (tag false) (tag false) i j + dyad (tag true) (tag true) i j) / 2

/-- Unit norms of the two spectator branch kets suffice for unconditional
spectator cancellation. This result does not require a product spectator ket. -/
theorem unconditional_tag_eq_mixture {Tag Spectator : Type*} [Fintype Spectator]
    (tag : Bool → Ket Tag) (spectator : Bool → Ket Spectator)
    (h : ∀ b, overlap (spectator b) (spectator b) = 1) :
    tracePath (reducedPathTag tag spectator) = tagMixture tag := by
  ext i j
  simp only [tracePath, tagMixture, Fintype.sum_bool, path_tag_entry, h, mul_one]
  ring

section Product

variable {Site : Type*} {Basis : Site → Type*}

/-- The tensor product of site kets in the dependent product basis. Site
dimensions may differ. When the site type is empty the empty product is one. -/
def productKet [Fintype Site] (kets : (j : Site) → Ket (Basis j)) :
    Ket ((j : Site) → Basis j) :=
  fun x => ∏ j, kets j (x j)

variable [Fintype Site] [DecidableEq Site] [∀ j, Fintype (Basis j)]

/-- Factor the inner product of two spectator tensor products. -/
theorem product_overlap (bra ket : (j : Site) → Ket (Basis j)) :
    overlap (productKet bra) (productKet ket) = ∏ j, overlap (bra j) (ket j) := by
  simp only [overlap, productKet, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j k => star (bra j k) * ket j k)).symm

/-- In the left/right block, every discarded site contributes its own
right-bra/left-ket overlap to the coherence. -/
theorem off_diagonal_product {Tag : Type*} (tag : Bool → Ket Tag)
    (spectator : Bool → (j : Site) → Ket (Basis j)) (i j : Tag) :
    reducedPathTag tag (fun b => productKet (spectator b)) (false, i) (true, j) =
      (1 / 2 : ℂ) * dyad (tag false) (tag true) i j *
        (∏ k, overlap (spectator true k) (spectator false k)) := by
  rw [path_tag_entry, product_overlap]

/-- Each normalized discarded clock supplies a factor of one on a diagonal
branch, so the unconditional tagged marginal is the same two-state mixture. -/
theorem unconditional_tag_product {Tag : Type*} (tag : Bool → Ket Tag)
    (spectator : Bool → (j : Site) → Ket (Basis j))
    (normalized : ∀ b j, overlap (spectator b j) (spectator b j) = 1) :
    tracePath (reducedPathTag tag (fun b => productKet (spectator b))) = tagMixture tag := by
  apply unconditional_tag_eq_mixture
  intro b
  rw [product_overlap]
  simp [normalized]

end Product

/-- Retained local motion can also be traced out. This gives the mixture of
the two branch-local internal density operators after discarding the other sites. -/
theorem trace_tag_motion {Internal Motion Spectator : Type*}
    [Fintype Motion] [Fintype Spectator]
    (tag : Bool → Ket (Internal × Motion)) (spectator : Bool → Ket Spectator)
    (h : ∀ b, overlap (spectator b) (spectator b) = 1) :
    traceRight (tracePath (reducedPathTag tag spectator)) =
      fun i j => (traceRight (dyad (tag false) (tag false)) i j +
        traceRight (dyad (tag true) (tag true)) i j) / 2 := by
  rw [unconditional_tag_eq_mixture tag spectator h]
  ext i j
  simp only [traceRight, tagMixture, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib]

end

end ClockArray

#print axioms ClockArray.path_tag_entry
#print axioms ClockArray.source_entry
#print axioms ClockArray.balanced_state_trace_one
#print axioms ClockArray.unconditional_tag_eq_mixture
#print axioms ClockArray.product_overlap
#print axioms ClockArray.off_diagonal_product
#print axioms ClockArray.unconditional_tag_product
#print axioms ClockArray.trace_tag_motion
