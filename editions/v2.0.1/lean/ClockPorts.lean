import RamseyParity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
namespace ClockPorts

noncomputable section

/-- Compress the joint density matrix with the physical balanced source analyzer ket. -/
def portKet (z : ℂ) (s b : Bool) : ℂ :=
  RamseyParity.balancedComponent * (if b then RamseyParity.sign s * z else 1)

def readPort {T : Type*} (z : ℂ) (s : Bool)
    (ρ : Matrix (Bool × T) (Bool × T) ℂ) : Matrix T T ℂ :=
  fun i j => ∑ b, ∑ c, conj (portKet z s b) * ρ (b,i) (c,j) * portKet z s c

/-- The left-to-right coherence is the upper off-diagonal block. The diagonal
blocks have trace one before the factor 1/2 of the balanced preparation. -/
def blocks {T : Type*} (L R C : Matrix T T ℂ) : Matrix (Bool × T) (Bool × T) ℂ :=
  fun x y => (1/2 : ℂ) * (match x.1, y.1 with
    | false, false => L x.2 y.2
    | true, true => R x.2 y.2
    | false, true => C x.2 y.2
    | true, false => conj (C y.2 x.2))

private theorem conj_balanced : conj RamseyParity.balancedComponent =
    RamseyParity.balancedComponent := by exact Complex.conj_ofReal _

/-- Eq. (2), for arbitrary tag dimension, coherence and analyzer phase. -/
theorem port_block_entry {T : Type*} (L R C : Matrix T T ℂ)
    (z : ℂ) (hz : conj z * z = 1) (s : Bool) (i j : T) :
    readPort z s (blocks L R C) i j =
      (L i j + R i j + RamseyParity.sign s * (z * C i j + conj z * conj (C j i))) / 4 := by
  have hn := RamseyParity.balanced_component_mul
  have core (A B D F w : ℂ) (hw : conj w * w = 1) :
      RamseyParity.balancedComponent * (1/2 * A) * RamseyParity.balancedComponent +
      RamseyParity.balancedComponent * (1/2 * B) * (RamseyParity.balancedComponent * w) +
      (RamseyParity.balancedComponent * conj w * (1/2 * D) * RamseyParity.balancedComponent +
       RamseyParity.balancedComponent * conj w * (1/2 * F) * (RamseyParity.balancedComponent * w)) =
      (A+F+(w*B+conj w*D))/4 := by
    linear_combination (A+B*w+conj w*D+conj w*w*F)/2 * hn + F/4 * hw
  cases s <;> simp only [readPort, Fintype.sum_bool, portKet, blocks, RamseyParity.sign,
    Bool.false_eq_true, if_false, if_true, one_mul, mul_one, map_mul, conj_balanced, neg_mul,
    map_neg]
  · convert core (L i j) (C i j) (conj (C j i)) (R i j) z hz using 1; simp; ring
  · convert core (L i j) (C i j) (conj (C j i)) (R i j) (-z) (by simpa using hz) using 1 <;>
      simp <;> ring

theorem sum_ports {T : Type*} (L R C : Matrix T T ℂ) (z : ℂ) (hz : conj z * z = 1) :
    readPort z false (blocks L R C) + readPort z true (blocks L R C) =
      (1 / 2 : ℂ) • (L+R) := by
  ext i j
  simp only [Matrix.add_apply, port_block_entry L R C z hz, RamseyParity.sign, Bool.false_eq_true,
    if_true, if_false, one_mul, neg_one_mul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The real Born weight of either port for unit-trace branches. -/
theorem port_weight {T : Type*} [Fintype T] (L R C : Matrix T T ℂ)
    (hL : L.trace = 1) (hR : R.trace = 1) (z : ℂ) (hz : conj z * z = 1) (s : Bool) :
    (readPort z s (blocks L R C)).trace.re =
      (1 + RamseyParity.sign s * (z * C.trace).re) / 2 := by
  have tr : (readPort z s (blocks L R C)).trace =
      (2 + RamseyParity.sign s * (z*C.trace + conj (z*C.trace)))/4 := by
    simp only [Matrix.trace, Matrix.diag_apply] at *
    simp only [port_block_entry L R C z hz s, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← map_sum, map_mul, hL, hR]
    ring
  rw [tr]
  cases s <;> simp [RamseyParity.sign] <;> ring

/-- A physical phase is dimensionless and can be written as exp(iφ). -/
theorem analyzer_phase_unit (φ : ℝ) :
    conj (Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_I]

/-- The analyzer ket has unit norm for either source-port sign. -/
theorem portKet_unit (z : ℂ) (hz : conj z * z = 1) (s : Bool) :
    ∑ b, conj (portKet z s b) * portKet z s b = 1 := by
  have h := RamseyParity.balanced_component_mul
  cases s <;> simp [portKet, RamseyParity.sign, conj_balanced] <;>
    linear_combination (1 + conj z * z) * h + (1 / 2 : ℂ) * hz

/-- Embed a tag ket into the joint source-tag space at the given analyzer port. -/
def portEmbedding {T : Type*} [DecidableEq T] (z : ℂ) (s : Bool) :
    Matrix (Bool × T) T ℂ := fun x j => if x.2 = j then portKet z s x.1 else 0

theorem readPort_eq_compression {T : Type*} [Fintype T] [DecidableEq T]
    (z : ℂ) (s : Bool) (ρ : Matrix (Bool × T) (Bool × T) ℂ) :
    readPort z s ρ = (portEmbedding z s)ᴴ * ρ * portEmbedding z s := by
  ext i j
  simp [readPort, portEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite, ite_mul, eq_comm]
  ring

/-- Positivity follows from positivity of the full density block matrix. -/
theorem readPort_positive {T : Type*} [Fintype T] (z : ℂ) (s : Bool)
    (ρ : Matrix (Bool × T) (Bool × T) ℂ) (hρ : ρ.PosSemidef) :
    (readPort z s ρ).PosSemidef := by
  classical
  rw [readPort_eq_compression]
  exact hρ.conjTranspose_mul_mul_same (portEmbedding z s)

def weight {T : Type*} [Fintype T] (B : Matrix T T ℂ) : ℝ := B.trace.re

def outcome {T : Type*} [Fintype T] (E B : Matrix T T ℂ) : ℝ := (E * B).trace.re

def conditional {T : Type*} [Fintype T] (B : Matrix T T ℂ) : Matrix T T ℂ :=
  (weight B)⁻¹ • B

theorem weight_nonneg {T : Type*} [Fintype T] {B : Matrix T T ℂ}
    (hB : B.PosSemidef) : 0 ≤ weight B :=
  (Complex.nonneg_iff.mp hB.trace_nonneg).1

/-- Positive port weight is precisely the condition needed for this normalization. -/
theorem conditional_density {T : Type*} [Fintype T] {B : Matrix T T ℂ}
    (hB : B.PosSemidef) (h : 0 < weight B) :
    (conditional B).PosSemidef ∧ (conditional B).trace = 1 := by
  refine ⟨hB.smul (inv_nonneg.mpr h.le), ?_⟩
  have hr : B.trace = (weight B : ℂ) := by
    have hi := (Complex.nonneg_iff.mp hB.trace_nonneg).2
    apply Complex.ext <;> simp [weight, hi]
  rw [conditional, Matrix.trace_smul, hr, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h.ne', Complex.ofReal_one]

theorem conditional_probability {T : Type*} [Fintype T]
    (E B : Matrix T T ℂ) (h : 0 < weight B) :
    outcome E (conditional B) = outcome E B / weight B ∧
    weight B * outcome E (conditional B) = outcome E B := by
  have he : outcome E (conditional B) = outcome E B / weight B := by
    unfold outcome conditional
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re]
    exact mul_comm _ _
  refine ⟨he, ?_⟩
  rw [he]
  calc
    _ = outcome E B * (weight B * (weight B)⁻¹) := by ring
    _ = outcome E B := by rw [mul_inv_cancel₀ h.ne', mul_one]

/-- Summing the joint tag readout counts probabilities per preparation. -/
theorem sum_joint_outcomes {T : Type*} [Fintype T] (L R C E : Matrix T T ℂ)
    (z : ℂ) (hz : conj z * z = 1) :
    outcome E (readPort z false (blocks L R C)) +
      outcome E (readPort z true (blocks L R C)) =
      outcome E ((1 / 2 : ℂ) • (L + R)) := by
  rw [← sum_ports L R C z hz]
  simp [outcome, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem blocks_trace_one {T : Type*} [Fintype T] (L R C : Matrix T T ℂ)
    (hL : L.trace = 1) (hR : R.trace = 1) : (blocks L R C).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply] at *
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [blocks, ← Finset.mul_sum, hL, hR]
  norm_num

/-- Write the source fringe in its overlap-product form from the branch trace.
The factor exp(iφ) uses an analyzer angle in radians and the result is a
dimensionless probability per preparation. -/
theorem port_weight_overlap_product {T J : Type*} [Fintype T] [Fintype J]
    (L R C : Matrix T T ℂ) (hL : L.trace = 1) (hR : R.trace = 1)
    (g : J → ℂ) (hC : C.trace = ∏ j, g j) (φ : ℝ) (s : Bool) :
    weight (readPort (Complex.exp ((φ : ℂ) * Complex.I)) s (blocks L R C)) =
      (1 + RamseyParity.sign s * (Complex.exp ((φ : ℂ) * Complex.I) * ∏ j, g j).re) / 2 := by
  rw [weight, port_weight L R C hL hR _ (analyzer_phase_unit φ) s, hC]

/-- A physical normalized block gives nonnegative port weights adding to one. -/
theorem physical_port_weights {T : Type*} [Fintype T] (L R C : Matrix T T ℂ)
    (hρ : (blocks L R C).PosSemidef) (hL : L.trace = 1) (hR : R.trace = 1)
    (z : ℂ) (hz : conj z * z = 1) :
    (∀ s, 0 ≤ weight (readPort z s (blocks L R C))) ∧
      weight (readPort z false (blocks L R C)) +
        weight (readPort z true (blocks L R C)) = 1 := by
  refine ⟨fun s => weight_nonneg (readPort_positive z s _ hρ), ?_⟩
  unfold weight
  rw [port_weight L R C hL hR z hz false, port_weight L R C hL hR z hz true]
  simp [RamseyParity.sign]
  ring

/-- When both weights are positive, weighting the two conditional readouts
recovers the unconditional tag readout. -/
theorem sum_weighted_conditional {T : Type*} [Fintype T] (L R C E : Matrix T T ℂ)
    (z : ℂ) (hz : conj z * z = 1)
    (h : ∀ s, 0 < weight (readPort z s (blocks L R C))) :
    (∑ s, weight (readPort z s (blocks L R C)) *
      outcome E (conditional (readPort z s (blocks L R C)))) =
      outcome E ((1 / 2 : ℂ) • (L + R)) := by
  simp only [fun s => (conditional_probability E (readPort z s (blocks L R C)) (h s)).2,
    Fintype.sum_bool]
  rw [add_comm]
  exact sum_joint_outcomes L R C E z hz

#print axioms blocks_trace_one
#print axioms port_weight_overlap_product
#print axioms physical_port_weights
#print axioms sum_weighted_conditional
#print axioms analyzer_phase_unit
#print axioms portKet_unit
#print axioms readPort_positive
#print axioms conditional_density
#print axioms conditional_probability
#print axioms sum_joint_outcomes
#print axioms port_block_entry
#print axioms sum_ports
#print axioms port_weight
end
end ClockPorts
