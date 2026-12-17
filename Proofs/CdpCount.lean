import ProjectionSummation

noncomputable section
namespace SelfNormalized.ProjectionSummation
open Finset RectangleSieve Real
open scoped BigOperators

/-- The only two specializations of the Gaussian product inequality required by
reconstruction: interval indicators and the binary transform of the exit count. -/
structure CountHolder {p : ℕ} (G : Weights p) (s : Fin p → ℝ) (K : ℝ) : Prop where
  zeroCount : G ∅ ≤ ∏ j, (1-s j)^(K⁻¹)
  transform : ∀ z : ℝ, 0 ≤ z → countMoment G z ≤
     ∏ j, (1+(((1+z)^K)-1)*s j)^(K⁻¹)

private theorem prod_exp_bound {p : ℕ} {K : ℝ} (hK : 0<K)
    (u : Fin p → ℝ) (hu : ∀ j, -1 ≤ u j) :
    ∏ j, (1+u j)^(K⁻¹) ≤ Real.exp ((∑ j, u j)/K) := by
  calc
    _ ≤ ∏ j, Real.exp ((u j)/K) := by
      refine prod_le_prod (fun j _ => Real.rpow_nonneg (by linarith [hu j]) _) (fun j _ => ?_)
      rw [div_eq_mul_inv,Real.exp_mul]
      apply Real.rpow_le_rpow (by linarith [hu j]) _ (inv_nonneg.mpr hK.le)
      linarith [Real.add_one_le_exp (u j)]
    _ = _ := by rw [Finset.sum_div, Real.exp_sum]

/-- The CDP inequality on a retained hyper-rectangle implies an explicit
Gaussian exit-count bound at *every* nonnegative tilt. -/
theorem countHolder_estimate {p : ℕ} (G : Weights p) (s : Fin p → ℝ) (K D z : ℝ)
    (hK : 0<K) (hs : ∀ j, 0≤s j ∧ s j≤1) (hz : 0≤z)
    (retain : Real.exp (-(4*D)) ≤ G ∅) (hh : CountHolder G s K) :
    countMoment G z ≤ Real.exp ((4*((1+z)^K-1))*D) := by
  have h1 := prod_exp_bound hK (fun j => -s j) (fun j => by dsimp; linarith [(hs j).2])
  simp only [← sub_eq_add_neg, sum_neg_distrib] at h1
  have hl := Real.exp_le_exp.mp ((retain.trans hh.zeroCount).trans h1)
  have totals : (∑j, s j)/K ≤ 4*D := by rw [neg_div] at hl; linarith
  let a := ((1+z)^K-1)
  have ha : 0≤a := by
    have base : (1:ℝ) ≤ 1+z := by linarith
    have := Real.rpow_le_rpow zero_le_one base hK.le
    simpa [a] using (sub_nonneg.mpr (by simpa using this) : 0≤(1+z)^K-1)
  have h2 := prod_exp_bound hK (fun j => a*s j) (fun j => by change -1 ≤ a*s j; linarith [mul_nonneg ha (hs j).1])
  refine (hh.transform z hz).trans (h2.trans (Real.exp_le_exp.mpr ?_))
  rw [←mul_sum,mul_div_assoc]
  have := mul_le_mul_of_nonneg_left totals ha
  calc _ ≤ a*(4*D) := this
       _ = _ := by dsimp [a]; ring

/-- The exact-pattern probabilities of independent Bernoulli violations. -/
def independentPatterns {p : ℕ} (s : Fin p → ℝ) : Weights p :=
  fun T => (∏ j ∈ T, s j) * ∏ j ∈ Tᶜ, (1-s j)

/-- Independent coordinate violations satisfy the needed count form of Gaussian
Hölder at K = 1, including for degenerate success probabilities. -/
theorem independent_countHolder {p : ℕ} (s : Fin p → ℝ) :
    CountHolder (independentPatterns s) s 1 := by
  classical
  constructor
  · simp [independentPatterns]
  · intro z _
    apply le_of_eq
    simp only [inv_one,Real.rpow_one,add_sub_cancel_left]
    unfold countMoment independentPatterns
    calc
      _ = ∑ T : Finset (Fin p), (∏ j ∈ T, s j*(1+z)) * ∏ j ∈ Tᶜ, (1-s j) := by
        apply sum_congr rfl; intro T _; rw [prod_mul_distrib,prod_const]; ring
      _ = ∏ j, (s j*(1+z)+(1-s j)) := (Fintype.prod_add _ _).symm
      _ = _ := by apply prod_congr rfl; intro j _; ring

open MeasureTheory

/-- Exact identity between the finite atom generating polynomial and the
expectation of the exit count on the actual sample space. -/
theorem countMoment_integral {p} {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω)
    [IsFiniteMeasure G] (bad : Ω → Finset (Fin p))
    (hbad : ∀ T, MeasurableSet (bad ⁻¹' {T})) (z : ℝ) :
    countMoment (atoms G bad) z = ∫ x, (1+z)^(bad x).card ∂G := by
  classical
  let f := fun (T : Finset (Fin p)) => (bad ⁻¹' {T}).indicator (fun _ => (1+z)^T.card)
  have hz (x : Ω) : ∑ T, f T x = (1+z)^(bad x).card := by
    simp [f,Set.indicator_apply,Set.mem_preimage]
  calc
    _ = ∑ T, ∫ x, f T x ∂G := by
      apply sum_congr rfl; intro T _
      simp [f,atoms,integral_indicator_const _ (hbad T)]
    _ = ∫ x, ∑ T, f T x ∂G := (integral_finset_sum _ (fun T _ => (integrable_const _).indicator (hbad T))).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hz)

/-- Coordinates in which the sample falls in the given exit set. -/
def exitPattern {p : ℕ} {X : Type*} (exit : Fin p → Set X) (x : Fin p → X) : Finset (Fin p) :=
  by classical exact univ.filter fun j => x j ∈ exit j

theorem exitPattern_preimage {p : ℕ} {X : Type*} (exit : Fin p → Set X)
    (T : Finset (Fin p)) :
    exitPattern exit ⁻¹' {T} = Set.univ.pi (fun j => if j ∈ T then exit j else (exit j)ᶜ) := by
  classical
  ext x; rw [Set.mem_univ_pi]; change (exitPattern exit x = T) ↔ _
  constructor
  · intro e j
    have h : j ∈ exitPattern exit x ↔ j ∈ T := by rw [e]
    simp only [exitPattern,mem_filter,mem_univ,true_and] at h
    split <;> rename_i hj
    · exact h.mpr hj
    · exact fun hx => hj (h.mp hx)
  · intro hall; ext j
    have h := hall j
    by_cases hj : j ∈ T <;> simpa [exitPattern,hj] using h

/-- Binary coordinate patterns factor exactly for a product of probability laws. -/
theorem atoms_product {p : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin p → Measure X) [∀ j, IsProbabilityMeasure (μ j)] (exit : Fin p → Set X)
    (he : ∀ j, MeasurableSet (exit j)) :
    atoms (Measure.pi μ) (exitPattern exit) = independentPatterns (fun j => (μ j).real (exit j)) := by
  classical
  funext T
  unfold atoms independentPatterns
  rw [exitPattern_preimage,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  rw [←prod_mul_prod_compl T]
  congr 1
  · apply prod_congr rfl; intro j hj
    simp [hj,measureReal_def]
  · apply prod_congr rfl; intro j hj
    have hn : j ∉ T := mem_compl.mp hj
    simp only [hn,ite_false,←measureReal_def,measureReal_compl (he j),measureReal_univ_eq_one]

/-- Product Gaussian laws are one instance. No regularity of the exit sets
beyond measurability is needed for this count estimate. -/
theorem independent_population_count {p : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin p → Measure X) [∀ j, IsProbabilityMeasure (μ j)] (exit : Fin p → Set X)
    (he : ∀ j, MeasurableSet (exit j)) (D z : ℝ) (hz : 0 ≤ z)
    (retain : Real.exp (-(4*D)) ≤ (Measure.pi μ).real (exitPattern exit ⁻¹' {∅})) :
    countMoment (atoms (Measure.pi μ) (exitPattern exit)) z ≤ Real.exp (4*z*D) := by
  let s := fun j => (μ j).real (exit j)
  have h := countHolder_estimate (atoms (Measure.pi μ) (exitPattern exit)) s 1 D z
    zero_lt_one (fun _ => ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩) hz retain (by
      rw [atoms_product μ exit he]; exact independent_countHolder s)
  simpa using h

/-- Explicit Gaussian generating-function exponent and final sieve cutoff.
The choice of the latter is made after the projection precision and the Taylor degree. -/
def momentExponent (K z : ℝ) := 4*((1+z)^K-1)

def sieveCutoff (D B C K X : ℝ) : ℕ :=
  1 + ⌈2*((5*C*B)+momentExponent K (Real.exp 1)+X)*D⌉₊

/-- Close the aggregate error directly from the *raw* relative projection
comparison, the polynomial degree and coefficient envelope, and the Gaussian
product inequality. The explicitly chosen sieve cutoff may exceed p. -/
theorem aggregate_raw {p : ℕ} (P S G : Weights p) (s : Fin p → ℝ)
    (hp : ∀ T, 0 ≤ P T) (hg : ∀ T, 0 ≤ G T)
    (mass : intersection P ∅=intersection S ∅)
    {D B C K c X m : ℝ} (Dp : 0<D) (largeD : 1≤Real.log D) (hC : 0≤C)
    (hpK : 0<K) (hsc : ∀ j, 0≤ s j ∧ s j≤1) (hc : 0≤c)
    (hm : 0<m) (hmd : m≤D) (hmB : m*Real.log D ≤ B*D) (hcdeg : C*m≤D/2)
    (retain : Real.exp (-(4*D)) ≤ G ∅) (holder : CountHolder G s K)
    (raw : ∀ i ∈ Ico (sieveCutoff D B C K X) (p+1),
      ∀ J ∈ (univ : Finset (Fin p)).powersetCard i, |intersection S J| ≤
         Real.exp (C*m*Real.log (Real.exp 1*m*D) + C*m*Real.log (1+(i:ℝ))) * intersection G J)
    (low : ∀ i, 1 ≤ i → i ≤ min (sieveCutoff D B C K X) p →
      ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |intersection P J - intersection S J| ≤
         Real.exp (-((momentExponent K c+X)*D))*(c^i*intersection G J)) :
    |P ∅ - S ∅| ≤ 2*Real.exp (-(X*D)) := by
  have hcut : (5*C*B+momentExponent K (Real.exp 1)+X)*D ≤ (sieveCutoff D B C K X:ℝ)/2 := by
    have H := Nat.le_ceil (2*((5*C*B)+momentExponent K (Real.exp 1)+X)*D)
    unfold sieveCutoff
    push_cast
    linarith
  refine reconstruct (m:=sieveCutoff D B C K X) (by unfold sieveCutoff; omega)
    P S G hp hg mass hc Dp.le hcut (le_refl (momentExponent K c+X))
    (countHolder_estimate G s K D c hpK hsc hc retain holder)
    (countHolder_estimate G s K D (Real.exp 1) hpK hsc (Real.exp_pos _).le retain holder) ?_ low
  intro i hi J hJ
  refine (raw i hi J hJ).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
  · exact sublinear_degree largeD hC hm hmd hmB hcdeg (Nat.cast_nonneg i) Dp
  · unfold intersection
    exact sum_nonneg fun T _ => mul_nonneg (hg _) (by split <;> norm_num)

/-- When p itself is at most a fixed multiple of D, every level lies in the
sparse range. Exact inclusion-exclusion then avoids the signed coefficient
bound and all Gaussian Hölder inputs, for arbitrarily dependent G. -/
theorem full_sparse_aggregate {p} (P S G : Weights p)
    (gpos : ∀ T, 0 ≤ G T) (norm : ∑ T, G T=1)
    (mass : intersection P ∅=intersection S ∅) {D c b X : ℝ}
    (hc : 0≤c) (dim : (p:ℝ) ≤ b*D)
    (low : ∀ i, 1 ≤ i → i ≤ p → ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |intersection P J - intersection S J| ≤
         Real.exp (-((b*Real.log (1+c)+X)*D))*(c^i*intersection G J)) :
    |P ∅ - S ∅| ≤ Real.exp (-(X*D)) := by
  have base : 1 ≤ 1+c := by linarith
  have nonneglog : 0 ≤ Real.log (1+c) := Real.log_nonneg base
  have expbound : (1+c)^p ≤ Real.exp ((b*Real.log (1+c))*D) := by
    rw [← Real.rpow_natCast,←Real.exp_log (zero_lt_one.trans_le base)]
    simp only [Real.log_exp,←Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right dim nonneglog])
  have raw := sum_relative_projection_errors (le_refl p) P S G
        (Real.exp (-((b*Real.log (1+c)+X)*D))) c (Real.exp_pos _).le hc gpos mass low
  have hsum : (∑ T, G T*((1+c)^T.card-1)) ≤ Real.exp ((b*Real.log (1+c))*D) := by
    calc
      _ ≤ ∑ T, G T*(1+c)^p := by
        refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (gpos _)
        have card : T.card ≤ p := by simpa using Finset.card_le_univ T
        linarith [pow_le_pow_right₀ base card]
      _ = (1+c)^p := by rw [←sum_mul,norm,one_mul]
      _ ≤ _ := expbound
  have h := (full_projection_to_rectangle P S).trans (raw.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le))
  rw [←Real.exp_add] at h
  convert h using 2; ring

end SelfNormalized.ProjectionSummation
