import ClockPorts

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace ClockTagged

open RamseyParity

noncomputable section

variable {Site : Type*} [Fintype Site]

/-- The source and midpoint-analyzer amplitude with source ket
proportional to `|L⟩ + s z |R⟩`. -/
def amplitude (angles : Site → ℝ) (z : ℂ) (s : Bool) (x : StringOf Site) : ℂ :=
  (branchAmplitude angles false x + sign s * conj z * branchAmplitude angles true x) / 2

theorem amplitude_is_projection (angles : Site → ℝ) (z : ℂ) (s : Bool) (x : StringOf Site) :
    amplitude angles z s x =
      ∑ b : Bool, conj (ClockPorts.portKet z s b) *
        (balancedComponent * branchAmplitude angles b x) := by
  have hc : conj balancedComponent = balancedComponent := Complex.conj_ofReal _
  have h := balanced_component_mul
  cases s
  · simp [amplitude, ClockPorts.portKet, sign, hc]
    linear_combination -(branchAmplitude angles false x +
      conj z * branchAmplitude angles true x) * h
  · simp [amplitude, ClockPorts.portKet, sign, hc]
    linear_combination -(branchAmplitude angles false x -
      conj z * branchAmplitude angles true x) * h

def joint (angles : Site → ℝ) (z : ℂ) (s : Bool) (x : StringOf Site) : ℝ :=
  Complex.normSq (amplitude angles z s x)

theorem joint_nonneg (angles : Site → ℝ) (z : ℂ) (s : Bool) (x : StringOf Site) :
    0 ≤ joint angles z s x := Complex.normSq_nonneg _

private theorem analyzer_factor (z : ℂ) (hz : conj z * z = 1) (b : Bool) :
    Complex.normSq ((1 + sign (R := ℂ) b * conj z) / 2) =
      (1 + sign (R := ℝ) b * z.re) / 2 := by
  have hn : Complex.normSq z = 1 := by
    exact_mod_cast (Complex.normSq_eq_conj_mul_self.trans hz)
  rw [Complex.normSq_div, Complex.normSq_add]
  cases b <;> simp [sign, hn] <;> ring

theorem joint_linear (angles : Site → ℝ) (z : ℂ) (hz : conj z * z = 1)
    (s : Bool) (x : StringOf Site) :
    joint angles z s x =
      ((1 + sign (R := ℝ) s * (-1 : ℝ) ^ darkCount x * z.re) / 2) *
        stringProbability angles x := by
  have he : amplitude angles z s x =
      ((1 + sign s * (-1 : ℂ) ^ darkCount x * conj z) / 2) *
        branchAmplitude angles false x := by
    rw [amplitude, branch_right]
    ring
  rw [joint, he, Complex.normSq_mul, branch_born]
  rcases neg_one_pow_eq_or ℝ (darkCount x) with h | h
  · have hc : (-1 : ℂ) ^ darkCount x = 1 := by exact_mod_cast h
    rw [h, hc, mul_one, mul_one, analyzer_factor z hz s]
  · have hc : (-1 : ℂ) ^ darkCount x = -1 := by exact_mod_cast h
    rw [h, hc]
    cases s
    · simpa [sign] using congrArg (fun r => r * stringProbability angles x)
        (analyzer_factor z hz true)
    · simpa [sign] using congrArg (fun r => r * stringProbability angles x)
        (analyzer_factor z hz false)

variable [DecidableEq Site]

def portCount (angles : Site → ℝ) (z : ℂ) (s : Bool) : ℝ :=
  ∑ x : StringOf Site, joint angles z s x

def taggedCount (angles : Site → ℝ) (z : ℂ) (s : Bool) (i : Site) : ℝ :=
  ∑ x : StringOf Site, if x i then joint angles z s x else 0

def otherOverlap (angles : Site → ℝ) (i : Site) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, Real.cos (angles j)

private theorem sum_tagged_products (f : Site → Bool → ℝ) (i : Site) :
    (∑ x : StringOf Site, if x i then ∏ j, f j (x j) else 0) =
      f i true * ∏ j ∈ Finset.univ.erase i, ∑ b : Bool, f j b := by
  let g (j : Site) (b : Bool) : ℝ := if j = i ∧ b = false then 0 else f j b
  have h (x : StringOf Site) :
      (if x i then ∏ j, f j (x j) else 0) = ∏ j, g j (x j) := by
    cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (x j)) (Finset.mem_univ i)]
      simp [g, hx]
    · apply Finset.prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [g, hx]
      · simp [g, hji]
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : Site => Bool) g,
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, g j b) (Finset.mem_univ i)]
  have hi : (∑ b : Bool, g i b) = f i true := by simp [g]
  rw [hi]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [g, (Finset.mem_erase.mp hj).1]

private theorem local_sum (a : ℝ) : (∑ b : Bool, siteProbability a b) = 1 := by
  simp [siteProbability]

private theorem local_signed_sum (a : ℝ) :
    (∑ b : Bool, sign (R := ℝ) b * siteProbability a b) = Real.cos a := by
  simp only [Fintype.sum_bool, sign, siteProbability, Bool.false_eq_true, ↓reduceIte,
    one_mul, neg_one_mul]
  have h := Real.cos_two_mul' (a / 2)
  rw [show 2 * (a / 2) = a by ring] at h
  simpa [sub_eq_add_neg, add_comm] using h.symm

private theorem tagged_product (angles : Site → ℝ) (i : Site) :
    (∑ x : StringOf Site, if x i then stringProbability angles x else 0) =
      siteProbability (angles i) true := by
  simp only [stringProbability]
  rw [sum_tagged_products (fun j b => siteProbability (angles j) b) i]
  simp only [local_sum, Finset.prod_const_one, mul_one]

private theorem tagged_parity_moment (angles : Site → ℝ) (i : Site) :
    (∑ x : StringOf Site, if x i then (-1 : ℝ)^darkCount x * stringProbability angles x else 0) =
      - siteProbability (angles i) true * otherOverlap angles i := by
  simp only [← product_sign, stringProbability, ← Finset.prod_mul_distrib]
  rw [sum_tagged_products (fun j b => sign (R := ℝ) b * siteProbability (angles j) b) i]
  simp_rw [local_signed_sum]
  simp only [otherOverlap, sign, if_true, neg_one_mul]

/-- Counts per preparation at either source port, with every tag string retained. -/
theorem port_count (angles : Site → ℝ) (z : ℂ) (hz : conj z * z = 1) (s : Bool) :
    portCount angles z s = (1 + sign (R := ℝ) s * (∏ j, Real.cos (angles j)) * z.re) / 2 := by
  unfold portCount
  simp_rw [joint_linear angles z hz s]
  calc
    _ = (∑ x : StringOf Site, (stringProbability angles x + (sign (R := ℝ) s * z.re) *
        ((-1 : ℝ)^darkCount x * stringProbability angles x))) / 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, string_normalized, parity_moment]
      ring

/-- Eq. (3) tagged dark joint count, obtained by summing over all other sites. -/
theorem tagged_count (angles : Site → ℝ) (z : ℂ) (hz : conj z * z = 1) (s : Bool) (i : Site) :
    taggedCount angles z s i = (siteProbability (angles i) true / 2) *
      (1 - sign (R := ℝ) s * otherOverlap angles i * z.re) := by
  unfold taggedCount
  simp_rw [joint_linear angles z hz s]
  calc
    _ = ((∑ x : StringOf Site, if x i then stringProbability angles x else 0) +
      (sign (R := ℝ) s * z.re) *
        (∑ x : StringOf Site, if x i then (-1 : ℝ)^darkCount x * stringProbability angles x else 0)) / 2 := by
      rw [div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      cases x i
      · simp
      · simp
        ring
    _ = _ := by
      rw [tagged_product, tagged_parity_moment]
      ring

theorem midpoint_arbitrary_phase (angles : Site → ℝ) (φ : ℝ) (s : Bool) (i : Site) :
    let z := Complex.exp ((φ : ℂ) * Complex.I)
    portCount angles z s =
      (1 + sign (R := ℝ) s * (∏ j, Real.cos (angles j)) * Real.cos φ) / 2 ∧
    taggedCount angles z s i = ((1 - Real.cos (angles i)) / 2 / 2) *
      (1 - sign (R := ℝ) s * otherOverlap angles i * Real.cos φ) := by
  dsimp only
  rw [port_count angles _ (ClockPorts.analyzer_phase_unit φ),
    tagged_count angles _ (ClockPorts.analyzer_phase_unit φ),
    Complex.exp_ofReal_mul_I_re, site_dark_cos]
  exact ⟨rfl, rfl⟩

#print axioms amplitude_is_projection
#print axioms midpoint_arbitrary_phase
end
end ClockTagged
