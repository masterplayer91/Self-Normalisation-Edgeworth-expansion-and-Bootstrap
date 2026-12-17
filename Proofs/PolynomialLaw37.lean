import DoubleDrawMeasure

/-! The polynomial counterexample at every n ≥ 3, in the original units.
The conclusions concern the observed scalar distribution and its iid products. -/
open private SelfNormalized.PolynomialObserved.mark_flip
  SelfNormalized.PolynomialObserved.gaussian_flip SelfNormalized.PolynomialObserved.consistency
  SelfNormalized.PolynomialObserved.mflip from Self_Normalized_Bootstrap
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalSection3
open PolynomialJoint RareColumns Real
variable {n : ℕ}

abbrev marginal (n : ℕ) := scalarLaw (cellRate n) (PolynomialScales.A n)
def sigma (n : ℕ) := sqrt (1+cellRate n * (PolynomialScales.A n)^2)

lemma basic_scales (hn : 3 ≤ n) : 2 ≤ (n:ℝ) ∧ 1 ≤ log n := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨by linarith,(le_log_iff_exp_le (by linarith : 0 < (n:ℝ))).mpr (by linarith [exp_one_lt_d9])⟩

lemma marginal_map (q A : ℝ) :
    MeasurePreserving (RareMoments.entry A) (RareMoments.law q) (scalarLaw q A) :=
  ⟨measurable_snd.add ((measurable_of_finite (shift A)).comp measurable_fst),rfl⟩

lemma scalar_symmetric (q A : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    MeasurePreserving (fun x : ℝ => -x) (scalarLaw q A) (scalarLaw q A) := by
  letI := markLaw_probability h0 h1
  have m := marginal_map q A
  have a := (SelfNormalized.PolynomialObserved.mark_flip false q).prod (SelfNormalized.PolynomialObserved.gaussian_flip false)
  refine ⟨measurable_neg,?_⟩
  change ((RareMoments.law q).map (RareMoments.entry A)).map Neg.neg = _
  rw [Measure.map_map measurable_neg m.measurable]
  have e : Neg.neg ∘ RareMoments.entry A =
      RareMoments.entry A ∘ Prod.map (SelfNormalized.PolynomialObserved.mflip false) (SignTail.flip false) := by
    funext z
    exact (SelfNormalized.PolynomialObserved.consistency false A z.2 z.1).symm
  rw [e]
  exact (m.comp a).map_eq

lemma identity_corr (μ : Measure ℝ) [IsProbabilityMeasure μ] {σ : ℝ} (hs : 0 < σ)
    (hμ : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = σ^2) (p : ℕ) (i j : Fin p) :
    (∫ x : Fin p → ℝ, x i / σ * (x j / σ) ∂Measure.pi (fun _ : Fin p => μ)) =
      if i=j then 1 else 0 := by
  let Q := Measure.pi fun _ : Fin p => μ
  have pres (k : Fin p) := PrepivotFailure.projection μ k
  have coord (k : Fin p) (r : ℕ) : (∫ x,x k ^ r ∂Q) = (∫ z,z^r ∂μ) := by
    have e := integral_map (μ:=Q) (measurable_pi_apply k).aemeasurable
      (measurable_id.pow_const r).aestronglyMeasurable
    rw [(pres k).map_eq] at e
    exact e.symm
  simp_rw [div_mul_div_comm,integral_div]
  split_ifs with h
  · subst j
    simp_rw [←sq]
    rw [coord i 2,hv,div_self (by positivity)]
  · have ind : iIndepFun (fun (k : Fin p) (x : Fin p → ℝ) => x k) Q := by
      apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply k).aemeasurable)).2
      change Q.map id = Measure.pi _
      rw [Measure.map_id]
      unfold Q; congr 1; funext k; exact (pres k).map_eq.symm
    have he := (ind.indepFun h).integral_mul' (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable
    have hi : (∫ x,x i ∂Q) = 0 := by simpa [hμ] using coord i 1
    rw [he,hi,zero_mul,zero_div]

lemma marginal_probability (hn : 3 ≤ n) : IsProbabilityMeasure (marginal n) := by
  obtain ⟨hn',hl⟩ := basic_scales hn
  obtain ⟨h0,h1,_⟩ := rate_constraints hn' hl
  letI := markLaw_probability h0 h1
  exact isProbabilityMeasure_map (marginal_map (cellRate n) (PolynomialScales.A n)).measurable.aemeasurable

lemma gap (hn : 3 ≤ n) (k : ℕ) (s t : Fin k → ℝ) (hf : 1 ≤ ∑ j, (s j^2+t j^2)) :
    ‖Cramer.phi (Measure.pi fun _ : Fin k => marginal n)
      (fun x => ∑ j, (s j*(x j/sigma n) + t j*((x j/sigma n)^2-1)))‖ ≤ exp (-(1/48:ℝ)) := by
  obtain ⟨hn',hl⟩ := basic_scales hn
  obtain ⟨h0,h1,h2⟩ := rate_constraints hn' hl
  have hq : cellRate n ≤ 1/2 := (le_mul_of_one_le_left h0 (by linarith : (1:ℝ)≤n)).trans h2
  have ha : 0 < PolynomialScales.A n := by
    have hx : 0 < (n:ℝ) := by linarith
    have hy : 0 < log n := by linarith
    unfold PolynomialScales.A PolynomialScales.L
    positivity
  have hlower : 1 ≤ (PolynomialScales.A n)^2 := by
    rw [PolynomialScales.A,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    exact one_le_pow₀ (one_le_rpow hl (by norm_num))
  have hs : sigma n ^ 2 = 1 + 1/(PolynomialScales.A n)^2 := by
    rw [sigma,sq_sqrt (by positivity),show cellRate n = 1/(PolynomialScales.A n)^4 from
      cellRate_eq (by linarith : 0 < log n)]
    field_simp
    ring
  have hu : sigma n ^ 2 ≤ 2 := by
    rw [hs]; linarith [(div_le_one (by positivity : 0 < (PolynomialScales.A n)^2)).mpr hlower]
  letI := markLaw_probability h0 h1
  letI := marginal_probability hn
  let A := PolynomialScales.A n
  let ν := RareMoments.law (cellRate n)
  have mp := measurePreserving_pi (fun _ : Fin k => ν)
    (fun _ => marginal n) (fun _ => marginal_map (cellRate n) A)
  have hb := QuadraticCramer.projected_cramer h0 hq (shift A) (by simp [shift])
    (σ:=sigma n) (by rw [hs];exact le_add_of_nonneg_right (by positivity)) hu s t hf
  let F := fun x : Fin k → ℝ => ∑ j, (s j*(x j/sigma n) + t j*((x j/sigma n)^2-1))
  have hm : Measurable (fun x => Complex.exp ((F x:ℂ)*Complex.I)) := by unfold F; fun_prop
  have he := integral_map (μ:=Measure.pi fun _ : Fin k => ν) mp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [mp.map_eq] at he
  change ‖∫ x, Complex.exp ((F x:ℂ)*Complex.I) ∂Measure.pi (fun _ : Fin k => marginal n)‖ ≤ _
  rw [he]
  exact hb

/-- All non-asymptotic population claims of Theorem 3.7(i), on the iid law. -/
structure Population37 (n : ℕ) : Prop where
  dimension : size n = ⌈(n:ℝ)*(log n)^3⌉₊
  amplitude : PolynomialScales.A n = sqrt n * (log n)^(5/8:ℝ)
  probability : cellRate n = 1/(PolynomialScales.A n)^4
  prob : IsProbabilityMeasure (marginal n)
  symmetric : MeasurePreserving (fun x : ℝ => -x) (marginal n) (marginal n)
  centered : (∫ x,x ∂marginal n) = 0
  positive : 0 < sigma n
  variance : (∫ x,x^2 ∂marginal n) = sigma n^2
  fourth : (∫ x,x^4 ∂marginal n) / (∫ x,x^2 ∂marginal n)^2 ≤ 4
  exp_moments : ∀ t:ℝ, Integrable (fun x:ℝ => exp (t*|x|)) (marginal n)
  correlation : ∀ i j : Fin (size n),
    (∫ x : Fin (size n) → ℝ, x i / sigma n * (x j / sigma n)
      ∂Measure.pi (fun _ : Fin (size n) => marginal n)) = if i=j then 1 else 0
  cramer : ∀ (k : ℕ) (s t : Fin k → ℝ), 1 ≤ ∑ j, (s j^2+t j^2) →
    ‖Cramer.phi (Measure.pi fun _ : Fin k => marginal n)
      (fun x => ∑ j, (s j*(x j/sigma n) + t j*((x j/sigma n)^2-1)))‖ ≤ exp (-(1/48:ℝ))

theorem population_3_7_i (hn : 3 ≤ n) : Population37 n := by
  obtain ⟨hn',hl⟩ := basic_scales hn
  obtain ⟨h0,h1,_⟩ := rate_constraints hn' hl
  letI := marginal_probability hn
  have hp : 0 < (n:ℝ) := by linarith
  have lp : 0 < log n := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  obtain ⟨hm,hf,he⟩ := scalarLaw_moments hn' hl
  have hv : (∫ x,x^2 ∂marginal n) = sigma n^2 := by
    unfold marginal scalarLaw
    rw [integral_map (f:=fun x:ℝ => x^2) (marginal_map (cellRate n) (PolynomialScales.A n)).measurable.aemeasurable
      (by fun_prop : Measurable (fun x:ℝ => x^2)).aestronglyMeasurable,sigma,sq_sqrt (by positivity)]
    exact (RareMoments.moments h0 h1).2.1
  refine ⟨?_,rfl,cellRate_eq lp,inferInstance,scalar_symmetric _ _ h0 h1,hm,hs,hv,hf,he,
    identity_corr (marginal n) hs hm hv (size n),gap hn⟩
  exact max_eq_right (Nat.ceil_pos.mpr (mul_pos hp (pow_pos lp _)))
end SelfNormalized.EmpiricalSection3
#print axioms SelfNormalized.EmpiricalSection3.population_3_7_i
