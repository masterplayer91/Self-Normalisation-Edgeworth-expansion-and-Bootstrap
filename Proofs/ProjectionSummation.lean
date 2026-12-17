import Self_Normalized_Bootstrap

/-! Summation of the Gaussian projection comparisons for the population expansions. -/

noncomputable section
namespace SelfNormalized.ProjectionSummation
open Finset RectangleSieve Real
open scoped BigOperators

/-- The exponential generating function of the number of violated faces, written
in terms of its exact-pattern probabilities. -/
def countMoment {p : ℕ} (G : Weights p) (z : ℝ) : ℝ :=
  ∑ T, G T * (1+z)^T.card

theorem sublinear_degree {D B C m k : ℝ}
    (hD : 1 ≤ Real.log D) (hC : 0 ≤ C)
    (hm : 0 < m) (hmd : m ≤ D) (hmB : m * Real.log D ≤ B*D)
    (hc : C*m ≤ D/2) (hk : 0 ≤ k) (hDp : 0 < D) :
    C*m*Real.log (Real.exp 1*m*D) + C*m*Real.log (1+k)
      ≤ 5*C*B*D+k/2 := by
  have oneD : 1 ≤ D := by
    by_contra! h
    have := Real.log_neg hDp h
    linarith
  have lm : Real.log m ≤ Real.log D := Real.log_le_log hm hmd
  have lh : Real.log (Real.exp 1*m*D) ≤ 3*Real.log D := by
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hm).ne' hDp.ne',
        Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp]
    linarith
  have twoLog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have dist : 1+k ≤ (2*D)*Real.exp (k/D) := by
    have e := Real.add_one_le_exp (k/D)
    have h0 : 0 ≤ k/D := div_nonneg hk hDp.le
    calc
      1+k ≤ 2*k+2*D := by linarith
      _ = (2*D)*(k/D+1) := by field_simp; ring
      _ ≤ (2*D)*Real.exp (k/D) := mul_le_mul_of_nonneg_left e (by positivity)
  have lk : Real.log (1+k) ≤ 2*Real.log D + k/D := by
    have h := Real.log_le_log (by linarith : 0<1+k) dist
    rw [Real.log_mul (by positivity : 2*D ≠ 0) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) hDp.ne', Real.log_exp] at h
    linarith
  have hd : C*m*(k/D) ≤ k/2 := by
    calc
      _ ≤ (D/2)*(k/D) := mul_le_mul_of_nonneg_right hc (div_nonneg hk hDp.le)
      _ = k/2 := by field_simp; ring
  have hμ := mul_le_mul_of_nonneg_left hmB hC
  have c1 := mul_le_mul_of_nonneg_left lh (mul_nonneg hC hm.le)
  have c2 := mul_le_mul_of_nonneg_left lk (mul_nonneg hC hm.le)
  nlinarith only [c1,c2,hμ,hd]

private theorem int_nonneg {p} (G : Weights p) (g : ∀ T, 0 ≤ G T) (J : Finset (Fin p)) :
    0 ≤ intersection G J := by
  classical
  unfold intersection
  exact sum_nonneg fun T _ => mul_nonneg (g _) (by split <;> norm_num)

private theorem weigh_all {p} (G : Weights p) (z : ℝ) :
    (∑ i ∈ range (p+1), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      z^i*intersection G J) = countMoment G z := by
  simpa only [level,Finset.mul_sum,countMoment] using gaussian_count_identity G z

/-- Bound a signed Bonferroni tail by a higher exponential moment of the
Gaussian count. No Gaussian independence is invoked in this finite identity. -/
theorem signed_terminal {p m : ℕ} (S G : Weights p) (g : ∀ T, 0 ≤ G T)
    {D U H X : ℝ} (hcut : (U+H+X)*D ≤ (m:ℝ)/2)
    (hmg : countMoment G (Real.exp 1) ≤ Real.exp (H*D))
    (hs : ∀ i ∈ Ico m (p+1), ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |intersection S J| ≤ Real.exp (U*D+(i:ℝ)/2)*intersection G J) :
    (∑ i ∈ Ico m (p+1), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
       |intersection S J|) ≤ Real.exp (-(X*D)) := by
  classical
  let f := fun i => ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
                        (Real.exp 1)^i*intersection G J
  have hf (i) : 0 ≤ f i :=
    sum_nonneg fun J _ => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (int_nonneg G g J)
  have ht : ∑ i ∈ Ico m (p+1), f i ≤ countMoment G (Real.exp 1) := by
    rw [←weigh_all]
    apply sum_le_sum_of_subset_of_nonneg (s:=Ico m (p+1))
    · intro i hi
      exact mem_range.mpr (mem_Ico.mp hi).2
    · exact fun i _ _ => hf i
  have one (i) (hi : i ∈ Ico m (p+1)) :
      ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |intersection S J|
      ≤ Real.exp (U*D-(m:ℝ)/2) * f i := by
    dsimp [f]; rw [mul_sum]
    apply sum_le_sum; intro J hJ
    refine (hs i hi J hJ).trans ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (int_nonneg G g J)
    rw [←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hik : (m:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    linarith
  calc
    _ ≤ ∑ i ∈ Ico m (p+1), Real.exp (U*D-(m:ℝ)/2)*f i := sum_le_sum one
    _ = Real.exp (U*D-(m:ℝ)/2)*∑ i ∈ Ico m (p+1), f i := (mul_sum ..).symm
    _ ≤ Real.exp (U*D-(m:ℝ)/2)*Real.exp (H*D) :=
      mul_le_mul_of_nonneg_left (ht.trans hmg) (Real.exp_pos _).le
    _ ≤ _ := by rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

/-- Complete finite reconstruction, including dimensions below the formal
Bonferroni cutoff. The cutoff may exceed the ambient dimension. -/
theorem reconstruct {p m : ℕ} (hm : 0<m) (P S G : Weights p)
    (hp : ∀ T, 0 ≤ P T) (g : ∀ T, 0 ≤ G T)
    (match0 : intersection P ∅ = intersection S ∅)
    {D U H Hc X V c : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hcut : (U+H+X)*D ≤ (m:ℝ)/2) (hprec : Hc+X ≤ V)
    (hM : countMoment G c ≤ Real.exp (Hc*D))
    (hmg : countMoment G (Real.exp 1) ≤ Real.exp (H*D))
    (hs : ∀ i ∈ Ico m (p+1), ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |intersection S J| ≤ Real.exp (U*D+(i:ℝ)/2)*intersection G J)
    (herr : ∀ i, 1 ≤ i → i ≤ min m p → ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |intersection P J - intersection S J| ≤ Real.exp (-(V*D))*(c^i*intersection G J)) :
    |P ∅ - S ∅| ≤ 2*Real.exp (-(X*D)) := by
  classical
  have hlow := sum_relative_projection_errors (Nat.min_le_right m p) P S G
      (Real.exp (-(V*D))) c (Real.exp_pos _).le hc g match0 herr
  have mg : (∑ B, G B*((1+c)^B.card-1)) ≤ countMoment G c :=
    sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (by linarith) (g B)
  have lo := hlow.trans (mul_le_mul_of_nonneg_left (mg.trans hM) (Real.exp_pos _).le)
  rw [←Real.exp_add] at lo
  have dec : Real.exp (-(V*D) + Hc*D) ≤ Real.exp (-(X*D)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hprec hD]
  have low := lo.trans dec
  by_cases cut : m ≤ p
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [min_eq_left cut] at low
    have tail := signed_terminal S G g hcut hmg hs
    have t := projection_to_rectangle cut P S hp
    simpa only [two_mul] using t.trans (add_le_add low tail)
  · rw [min_eq_right (by omega)] at low
    have t := (full_projection_to_rectangle P S).trans low
    linarith [Real.exp_pos (-(X*D))]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Reconstruction for actual finite measures. The intermediate signed polynomial
is represented by `U − V`; the proxy need not be positive. The comparison
probabilities are those of the very same face events under `P` and `G`. -/
theorem reconstruct_population {Ωs Ωg : Type*} [MeasurableSpace Ωs] [MeasurableSpace Ωg] {p m : ℕ} (hm : 0<m)
    (P : Measure Ω) (U V : Measure Ωs) (G : Measure Ωg) [IsProbabilityMeasure P] [IsFiniteMeasure U]
    [IsFiniteMeasure V] [IsProbabilityMeasure G]
    (bad : Ω → Finset (Fin p)) (badS : Ωs → Finset (Fin p)) (badG : Ωg → Finset (Fin p))
    (hbad : ∀ T, MeasurableSet (bad ⁻¹' {T}))
    (hbadS : ∀ T, MeasurableSet (badS ⁻¹' {T})) (hbadG : ∀ T, MeasurableSet (badG ⁻¹' {T}))
    (hMass : P.real Set.univ = U.real Set.univ - V.real Set.univ)
    {D U₀ H Hc X V₀ c : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hcut : (U₀+H+X)*D ≤ (m:ℝ)/2) (hprec : Hc+X ≤ V₀)
    (hM : countMoment (atoms G badG) c ≤ Real.exp (Hc*D))
    (hmg : countMoment (atoms G badG) (Real.exp 1) ≤ Real.exp (H*D))
    (hs : ∀ i ∈ Ico m (p+1), ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |U.real {x | J ⊆ badS x}-V.real {x | J ⊆ badS x}| ≤
      Real.exp (U₀*D+(i:ℝ)/2)*G.real {x | J ⊆ badG x})
    (herr : ∀ i, 1 ≤ i → i ≤ min m p → ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |P.real {x | J ⊆ bad x} - (U.real {x | J ⊆ badS x}-V.real {x | J ⊆ badS x})|
       ≤ Real.exp (-(V₀*D))*(c^i*G.real {x | J ⊆ badG x})) :
    |P.real (bad ⁻¹' {∅})-(U.real (badS ⁻¹' {∅})-V.real (badS ⁻¹' {∅}))|
      ≤ 2*Real.exp (-(X*D)) := by
  let S : Weights p := fun T => atoms U badS T - atoms V badS T
  have hS (J : Finset (Fin p)) : intersection S J = U.real {x | J ⊆ badS x}-V.real {x | J ⊆ badS x} := by
    rw [←atoms_intersection U badS hbadS J,←atoms_intersection V badS hbadS J]
    unfold intersection
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun T _ => by dsimp [S]; ring)
  have m0 : intersection (atoms P bad) ∅ = intersection S ∅ := by
    simpa only [atoms_intersection _ bad hbad, hS, empty_subset, Set.setOf_true] using hMass
  apply reconstruct hm (atoms P bad) S (atoms G badG) (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) m0 hc hD hcut hprec hM hmg
  · simpa only [hS,atoms_intersection _ bad hbad,atoms_intersection _ badG hbadG] using hs
  · simpa only [hS,atoms_intersection _ bad hbad,atoms_intersection _ badG hbadG] using herr

end SelfNormalized.ProjectionSummation
