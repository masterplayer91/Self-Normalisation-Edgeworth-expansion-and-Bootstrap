import SelfNormalized.Section835Independent
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- For large frequencies the support bound suffices. This avoids a
maximum-row loss in the squared-column concentration inequality. -/
theorem exp_all (P : ProbabilityMeasure Ω) (f : Ω → ℝ) (fm : Measurable f)
    (fb : ∀ᵐ z ∂(P : Measure Ω), |f z| ≤ B) (zero : (∫ z,f z ∂(P : Measure Ω)) = 0)
    (s : ℝ) :
    Integrable (fun z => exp (s*f z)) (P : Measure Ω) ∧
      (∫ z,exp (s*f z) ∂(P : Measure Ω)) ≤ exp (B^2*s^2) := by
  by_cases h : |s| * B ≤ 1
  · exact exp_center P f fm fb zero h
  have bd : ∀ᵐ z ∂(P:Measure Ω), exp (s*f z) ≤ exp (B^2*s^2) := by
    filter_upwards [fb] with z hz
    apply exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans ?_
    have a := le_mul_of_one_le_right (show 0 ≤ |s| * B by linarith) (le_of_not_ge h)
    rwa [←sq,mul_pow,sq_abs,mul_comm (s^2)] at a
  have i : Integrable (fun z => exp (s*f z)) (P:Measure Ω) := by
    refine (integrable_const (exp (B^2*s^2))).mono'
      (measurable_const.mul fm).exp.aestronglyMeasurable ?_
    filter_upwards [bd] with z hz
    simpa only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using hz
  exact ⟨i,by simpa using integral_mono_ae i (integrable_const _) bd⟩

theorem product_tail (P : ProbabilityMeasure Ω) (f : Fin n → Ω → ℝ) (b : Fin n → ℝ)
    (fm : ∀ i, Measurable (f i)) (fb : ∀ i, ∀ᵐ z ∂(P : Measure Ω), |f i z| ≤ b i)
    (zero : ∀ i,(∫ z, f i z ∂(P : Measure Ω)) = 0)
    {V : ℝ} (vp : 0 < V) (cap : ∑ i,(b i)^2 ≤ V) (dp : 0 < D) :
    (sample P n).real {x | 6*√(D*V) ≤ |∑ i,f i (x i)|} ≤ 2*exp (-9*D) := by
  let T := fun x : Fin n → Ω => ∑ i, f i (x i)
  let S := sample P n
  have prod (s : ℝ) : mgf T S s = ∏ i, ∫ z, exp (s*f i z) ∂(P:Measure Ω) := by
    let ms : ∀ _ : Fin n, MeasureSpace Ω := fun _ => ⟨(P:Measure Ω)⟩
    let sf : ∀ i, SigmaFinite (ms i).volume := fun _ => inferInstanceAs (SigmaFinite (P:Measure Ω))
    simp only [mgf,T,mul_sum,Real.exp_sum]
    exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => Ω) (fun i z => exp (s*f i z)) ms sf
  have bd (s : ℝ) : mgf T S s ≤ exp (V*s^2) := by
    rw [prod]
    have k := prod_le_prod (s:=univ)
      (fun i _ => integral_nonneg (μ:=(P:Measure Ω)) (fun z => (exp_pos (s*f i z)).le))
      (fun i _ => (exp_all P _ (fm i) (fb i) (zero i) s).2)
    rw [←Real.exp_sum,←sum_mul] at k
    exact k.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right cap (sq_nonneg _)))
  have int (s : ℝ) : Integrable (fun x => exp (s*T x)) S := by
    apply mgf_pos_iff.mp
    rw [prod]
    exact prod_pos fun i _ => integral_exp_pos (exp_all P _ (fm i) (fb i) (zero i) s).1
  let s := 3*√(D*V)/V
  let q := 6*√(D*V)
  have sp : 0 < s := by unfold s;positivity
  have top := (measure_ge_le_exp_mul_mgf (μ:=S) (X:=T) q sp.le (int s)).trans
    (mul_le_mul_of_nonneg_left (bd s) (exp_nonneg _))
  have bot := (measure_le_le_exp_mul_mgf (μ:=S) (X:=T) (-q) (neg_nonpos.mpr sp.le) (int (-s))).trans
    (mul_le_mul_of_nonneg_left (bd (-s)) (exp_nonneg _))
  have e : -s*q+V*s^2 = -9*D := by
    calc
      _ = -9*(√(D*V))^2/V := by unfold s q;field_simp;ring
      _ = _ := by rw [sq_sqrt (by positivity)];field_simp;ring
  rw [←Real.exp_add,e] at top
  rw [←Real.exp_add,show -(-s)*(-q)+V*(-s)^2 = -9*D by linarith only [e]] at bot
  have incl : {x | q ≤ |T x|} ⊆ {x| q≤T x} ∪ {x|T x≤ -q} := by
    intro x hx
    change q ≤ |T x| at hx
    rcases le_total 0 (T x) with h|h
    · rw [abs_of_nonneg h] at hx;exact Or.inl hx
    · rw [abs_of_nonpos h] at hx;exact Or.inr (by change T x ≤ _; linarith)
  exact (measureReal_mono (μ:=S) incl).trans ((measureReal_union_le _ _).trans
    ((add_le_add top bot).trans_eq (by ring)))
#print axioms product_tail
end OrdinaryWildThreeHalves.Calibration.Endpoints
