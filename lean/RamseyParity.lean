import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

namespace RamseyParity

noncomputable section

/-- True is a dark site outcome or the minus source port. -/
def sign {R : Type*} [One R] [Neg R] (bit : Bool) : R :=
  if bit then -1 else 1

/-- Real coefficient 1/√2 in a balanced two-component ket or bra. -/
def balancedComponent : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

theorem balanced_component_mul : balancedComponent * balancedComponent = (1 / 2 : ℂ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, hs]
    norm_num
  unfold balancedComponent
  rw [← Complex.ofReal_mul, h]
  norm_num

/-- Projection of a weighted pair of amplitudes onto the plus/minus analyzer. -/
def analyzerBra (minus energy : Bool) : ℂ :=
  balancedComponent * if energy then sign minus else 1

theorem two_component_projection (left right : ℂ) (minus : Bool) :
    (left + sign minus * right) / 2 =
      analyzerBra minus false * (balancedComponent * left) +
      analyzerBra minus true * (balancedComponent * right) := by
  simp only [analyzerBra, Bool.false_eq_true, ↓reduceIte, mul_one]
  symm
  calc
    _ = (balancedComponent * balancedComponent) * (left + sign minus * right) := by ring
    _ = _ := by rw [balanced_component_mul]; ring

/-- The half-angle phase factor with unit magnitude. -/
def halfPhase (a : ℝ) : ℂ :=
  (Real.cos (a / 2) : ℂ) + Complex.I * (Real.sin (a / 2) : ℂ)

/-- Project the normalized symmetric energy spinor onto a normalized midpoint
Ramsey analyzer. The two normalization factors multiply to 1/2. The right
branch changes the sign of the differential angle. -/
def localAmplitude (a : ℝ) (right dark : Bool) : ℂ :=
  let angle := if right then -a else a
  (halfPhase (-angle) + sign dark * halfPhase angle) / 2

/-- Energy-basis coefficient of the normalized branch spinor. -/
def energyKet (a : ℝ) (right energy : Bool) : ℂ :=
  let angle := if right then -a else a
  balancedComponent * halfPhase (if energy then angle else -angle)

/-- The half-sum form of the local amplitude is the actual calibrated projection. -/
theorem local_projection (a : ℝ) (right dark : Bool) :
    localAmplitude a right dark =
      analyzerBra dark false * energyKet a right false +
      analyzerBra dark true * energyKet a right true := by
  let angle := if right then -a else a
  simpa [localAmplitude, energyKet, angle] using
    two_component_projection (halfPhase (-angle)) (halfPhase angle) dark

theorem local_left_bright (a : ℝ) :
    localAmplitude a false false = (Real.cos (a / 2) : ℂ) := by
  simp [localAmplitude, halfPhase, sign, neg_div]
  ring

theorem local_left_dark (a : ℝ) :
    localAmplitude a false true = -Complex.I * (Real.sin (a / 2) : ℂ) := by
  simp [localAmplitude, halfPhase, sign, neg_div]
  ring

/-- The Ramsey projection computes the relative branch sign at each site. -/
theorem local_right (a : ℝ) (dark : Bool) :
    localAmplitude a true dark = sign dark * localAmplitude a false dark := by
  cases dark <;> simp [localAmplitude, sign] <;> ring

def siteProbability (a : ℝ) (dark : Bool) : ℝ :=
  if dark then Real.sin (a / 2) ^ 2 else Real.cos (a / 2) ^ 2

theorem local_born (a : ℝ) (dark : Bool) :
    Complex.normSq (localAmplitude a false dark) = siteProbability a dark := by
  cases dark
  · rw [local_left_bright, Complex.normSq_ofReal]
    simp [siteProbability, pow_two]
  · rw [local_left_dark, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I,
      Complex.normSq_ofReal]
    simp [siteProbability, pow_two]

theorem site_dark_cos (a : ℝ) :
    siteProbability a true = (1 - Real.cos a) / 2 := by
  have h := Real.cos_two_mul (a / 2)
  rw [show 2 * (a / 2) = a by ring] at h
  simp only [siteProbability, ↓reduceIte]
  rw [h, Real.sin_sq]
  ring

variable {Site : Type*} [Fintype Site]

/-- One measurement outcome in the product midpoint analyzer. -/
abbrev StringOf (S : Type*) := S → Bool

def darkCount (outcomes : StringOf Site) : ℕ :=
  ∑ j, if outcomes j then 1 else 0

def branchAmplitude (angles : Site → ℝ) (right : Bool) (outcomes : StringOf Site) : ℂ :=
  ∏ j, localAmplitude (angles j) right (outcomes j)

/-- Joint amplitude with the normalized balanced source and normalized
source analyzer, at aligned source phase. -/
def jointAmplitude (angles : Site → ℝ) (minus : Bool) (outcomes : StringOf Site) : ℂ :=
  (branchAmplitude angles false outcomes + sign minus * branchAmplitude angles true outcomes) / 2

/-- The same projection at the source yields the joint amplitude. -/
theorem joint_projection (angles : Site → ℝ) (minus : Bool) (outcomes : StringOf Site) :
    jointAmplitude angles minus outcomes =
      analyzerBra minus false * (balancedComponent * branchAmplitude angles false outcomes) +
      analyzerBra minus true * (balancedComponent * branchAmplitude angles true outcomes) := by
  exact two_component_projection _ _ _

def jointProbability (angles : Site → ℝ) (minus : Bool) (outcomes : StringOf Site) : ℝ :=
  Complex.normSq (jointAmplitude angles minus outcomes)

def stringProbability (angles : Site → ℝ) (outcomes : StringOf Site) : ℝ :=
  ∏ j, siteProbability (angles j) (outcomes j)

theorem product_sign {R : Type*} [CommRing R]
    (outcomes : StringOf Site) :
    (∏ j, sign (R := R) (outcomes j)) = (-1 : R) ^ darkCount outcomes := by
  rw [darkCount, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  cases outcomes j <;> simp [sign]

/-- Combining the local branches adds one minus sign per dark outcome. -/
theorem branch_right (angles : Site → ℝ) (outcomes : StringOf Site) :
    branchAmplitude angles true outcomes =
      (-1 : ℂ) ^ darkCount outcomes * branchAmplitude angles false outcomes := by
  simp only [branchAmplitude, local_right, Finset.prod_mul_distrib, product_sign]

/-- In the aligned readout, a string can occur only in its parity port. In
that port its amplitude equals the left-branch amplitude. -/
theorem joint_amplitude_parity (angles : Site → ℝ) (minus : Bool)
    (outcomes : StringOf Site) :
    jointAmplitude angles minus outcomes =
      if sign (R := ℂ) minus = (-1 : ℂ) ^ darkCount outcomes
      then branchAmplitude angles false outcomes else 0 := by
  rw [jointAmplitude, branch_right]
  rcases neg_one_pow_eq_or ℂ (darkCount outcomes) with h | h <;>
    cases minus <;> norm_num [sign, h]

theorem branch_born (angles : Site → ℝ) (outcomes : StringOf Site) :
    Complex.normSq (branchAmplitude angles false outcomes) =
      stringProbability angles outcomes := by
  simp only [branchAmplitude, stringProbability, map_prod, local_born]

/-- Complete joint Born law before discarding either port. -/
theorem joint_born (angles : Site → ℝ) (minus : Bool) (outcomes : StringOf Site) :
    jointProbability angles minus outcomes =
      if sign (R := ℂ) minus = (-1 : ℂ) ^ darkCount outcomes
      then stringProbability angles outcomes else 0 := by
  rw [jointProbability, joint_amplitude_parity]
  split <;> simp [branch_born]

/-- Discarding the port yields the product of the individual Ramsey count laws. -/
theorem sum_ports (angles : Site → ℝ) (outcomes : StringOf Site) :
    (∑ minus : Bool, jointProbability angles minus outcomes) =
      stringProbability angles outcomes := by
  rw [Fintype.sum_bool, joint_born, joint_born]
  rcases neg_one_pow_eq_or ℂ (darkCount outcomes) with h | h <;> norm_num [sign, h]

/-- Summing over all strings with the same number of dark outcomes. -/
def countProbability [DecidableEq Site] (angles : Site → ℝ) (k : ℕ) : ℝ :=
  ∑ outcomes : StringOf Site, if darkCount outcomes = k then stringProbability angles outcomes else 0

def jointCountProbability [DecidableEq Site] (angles : Site → ℝ) (minus : Bool) (k : ℕ) : ℝ :=
  ∑ outcomes : StringOf Site, if darkCount outcomes = k
    then jointProbability angles minus outcomes else 0

theorem joint_count_parity [DecidableEq Site] (angles : Site → ℝ) (minus : Bool) (k : ℕ) :
    jointCountProbability angles minus k =
      if sign (R := ℂ) minus = (-1 : ℂ) ^ k then countProbability angles k else 0 := by
  classical
  unfold jointCountProbability countProbability
  by_cases hp : sign (R := ℂ) minus = (-1 : ℂ) ^ k
  · rw [if_pos hp]
    apply Finset.sum_congr rfl
    intro outcomes _
    by_cases hk : darkCount outcomes = k
    · simp [hk, joint_born, hp]
    · simp [hk]
  · rw [if_neg hp, ← Finset.sum_const_zero]
    apply Finset.sum_congr rfl
    intro outcomes _
    by_cases hk : darkCount outcomes = k
    · simp [hk, joint_born, hp]
    · simp [hk]

variable [DecidableEq Site]

/-- The unconditioned outcome distribution has total probability one. -/
theorem string_normalized (angles : Site → ℝ) :
    (∑ outcomes : StringOf Site, stringProbability angles outcomes) = 1 := by
  simp only [stringProbability]
  rw [← Fintype.prod_sum (κ := fun _ : Site => Bool) (fun j b => siteProbability (angles j) b)]
  simp [siteProbability]

theorem joint_normalized (angles : Site → ℝ) :
    (∑ minus : Bool, ∑ outcomes : StringOf Site, jointProbability angles minus outcomes) = 1 := by
  rw [Finset.sum_comm]
  simp only [sum_ports, string_normalized]

/-- The unconditioned count-parity moment is the product of the site overlaps. -/
theorem parity_moment (angles : Site → ℝ) :
    (∑ outcomes : StringOf Site, (-1 : ℝ) ^ darkCount outcomes *
      stringProbability angles outcomes) = ∏ j, Real.cos (angles j) := by
  simp only [← product_sign, stringProbability, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Site => Bool)
    (fun j b => sign (R := ℝ) b * siteProbability (angles j) b)]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp only [sign, siteProbability, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  have h := Real.cos_two_mul' (angles j / 2)
  rw [show 2 * (angles j / 2) = angles j by ring] at h
  simpa [sub_eq_add_neg, add_comm] using h.symm

omit [DecidableEq Site] in
/-- Linearize the parity indicator to derive both port weights in one formula. -/
theorem joint_born_linear (angles : Site → ℝ) (minus : Bool) (outcomes : StringOf Site) :
    jointProbability angles minus outcomes =
      ((1 + sign (R := ℝ) minus * (-1 : ℝ) ^ darkCount outcomes) / 2) *
        stringProbability angles outcomes := by
  rw [joint_born]
  rcases neg_one_pow_eq_or ℝ (darkCount outcomes) with h | h
  · have hc : (-1 : ℂ) ^ darkCount outcomes = 1 := by
      exact_mod_cast h
    cases minus <;> norm_num [sign, h, hc]
  · have hc : (-1 : ℂ) ^ darkCount outcomes = -1 := by
      exact_mod_cast h
    cases minus <;> norm_num [sign, h, hc]

/-- Actual probability of recording either port, summed over every string. -/
theorem port_weight (angles : Site → ℝ) (minus : Bool) :
    (∑ outcomes : StringOf Site, jointProbability angles minus outcomes) =
      (1 + sign (R := ℝ) minus * ∏ j, Real.cos (angles j)) / 2 := by
  simp only [joint_born_linear]
  calc
    _ = (∑ outcomes : StringOf Site, (stringProbability angles outcomes +
        sign (R := ℝ) minus * ((-1 : ℝ) ^ darkCount outcomes *
          stringProbability angles outcomes))) / 2 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro outcomes _
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, string_normalized, parity_moment]

/-- The probability of an odd dark count agrees with the actual minus-port weight. -/
theorem odd_count_weight (angles : Site → ℝ) :
    (∑ outcomes : StringOf Site, if Odd (darkCount outcomes)
      then stringProbability angles outcomes else 0) =
      (1 - ∏ j, Real.cos (angles j)) / 2 := by
  classical
  calc
    _ = ∑ outcomes : StringOf Site, jointProbability angles true outcomes := by
      apply Finset.sum_congr rfl
      intro outcomes _
      rw [joint_born]
      by_cases ho : Odd (darkCount outcomes)
      · norm_num [ho, ho.neg_one_pow, sign]
      · have he : Even (darkCount outcomes) := Nat.not_odd_iff_even.mp ho
        norm_num [ho, he.neg_one_pow, sign]
    _ = _ := by
      simpa [sign, sub_eq_add_neg] using port_weight angles true

end

end RamseyParity

#print axioms RamseyParity.balanced_component_mul
#print axioms RamseyParity.local_projection
#print axioms RamseyParity.joint_projection
#print axioms RamseyParity.site_dark_cos
#print axioms RamseyParity.local_right
#print axioms RamseyParity.local_born
#print axioms RamseyParity.branch_right
#print axioms RamseyParity.joint_amplitude_parity
#print axioms RamseyParity.joint_born
#print axioms RamseyParity.sum_ports
#print axioms RamseyParity.joint_count_parity
#print axioms RamseyParity.string_normalized
#print axioms RamseyParity.joint_normalized
#print axioms RamseyParity.parity_moment
#print axioms RamseyParity.port_weight
#print axioms RamseyParity.odd_count_weight
