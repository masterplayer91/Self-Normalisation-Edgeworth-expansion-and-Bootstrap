import Wild45.Base
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 1800000

/- Adapted from Section833TiltBase and Section833Average. -/
theorem int_bdd {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {f:α→ℝ} (fm:Measurable f) {V:ℝ} (fb:∀x,|f x|≤V) : Integrable f μ :=
  (integrable_const V).mono' fm.aestronglyMeasurable (ae_of_all _ fb)

private theorem tilt_int {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {g:α→ℝ} {L:ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) :
    Integrable (fun x=>exp (g x)) (P:Measure α) :=
  int_bdd _ gm.exp (fun x=>by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap x)))

def rowTilt {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) {L:ℝ}
    (g:α→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L) : ProbabilityMeasure α :=
  ⟨(P:Measure α).tilted g, isProbabilityMeasure_tilted (tilt_int P gm cap)⟩

private theorem tilt_den_lower {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {g:α→ℝ} {L:ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) :
    exp (-L) ≤ ∫x,exp (g x) ∂(P:Measure α) := by
  simpa using integral_mono (integrable_const (μ:=(P:Measure α)) (exp (-L))) (tilt_int P gm cap)
    (fun x=>exp_le_exp.mpr (abs_le.mp (cap x)).1)

theorem tilted_expectation_bound {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {g:α→ℝ} {L:ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) {f:α→ℝ}
    (fi:Integrable f (P:Measure α)) (fn:∀x,0≤f x) :
    (∫x,f x ∂(rowTilt P g gm cap : Measure α)) ≤ exp (2*L)*(∫x,f x ∂(P:Measure α)) := by
  change (∫x,f x ∂(P:Measure α).tilted g) ≤ _
  rw [integral_tilted,←integral_const_mul]
  let Z:=∫x,exp (g x) ∂(P:Measure α)
  have dz:=tilt_den_lower P gm cap
  have zp:0<Z:=(exp_pos _).trans_le dz
  have rho(x):exp (g x)/Z≤exp (2*L):=by
    apply (div_le_iff₀ zp).mpr
    calc exp (g x) ≤ exp L:=exp_le_exp.mpr ((le_abs_self _).trans (cap x))
         _ = exp (2*L)*exp (-L):=by rw [←exp_add];congr 1;ring
         _ ≤ _ := mul_le_mul_of_nonneg_left dz (exp_nonneg _)
  let density:=fun x=> exp (g x)/Z
  have fd: Integrable (fun x=> density x*f x) (P:Measure α) := by
    apply (fi.const_mul (exp (2*L))).mono'
      (((gm.exp.div_const _).aestronglyMeasurable).mul fi.aestronglyMeasurable)
    filter_upwards with x
    change ‖exp (g x)/Z * f x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (div_nonneg (exp_nonneg _) zp.le) (fn x))]
    exact mul_le_mul_of_nonneg_right (rho x) (fn x)
  apply integral_mono fd (fi.const_mul _)
  exact fun x=>mul_le_mul_of_nonneg_right (rho x) (fn x)
theorem sample_row_preserving {α:Type*} [MeasurableSpace α] (Q:ProbabilityMeasure α) {n:ℕ} (i:Fin n):
    MeasurePreserving (fun x:Fin n→α=>x i) (sample Q n) (Q:Measure α):=by
  classical
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hS;rw [Measure.map_apply (measurable_pi_apply _) hS]
  change (Measure.pi fun _:Fin n=>(Q:Measure α)) ((Function.eval i) ⁻¹' S)=_
  rw [←univ_pi_update_univ,Measure.pi_pi]
  have id(j:Fin n):(Q:Measure α) (Function.update (fun _:Fin n=>Set.univ) i S j)=
      if j=i then (Q:Measure α) S else 1:=by by_cases h:j=i <;> simp [Function.update,h]
  simp only [id,Finset.prod_ite_eq',Finset.mem_univ,if_true]

theorem integrable_row_tilt {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) {L:ℝ}
    {g f:α→ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) (fi:Integrable f (P:Measure α)):
    Integrable f (rowTilt P g gm cap:Measure α):=by
  have eg:Integrable (fun x=>exp (g x)) (P:Measure α):=(integrable_const (exp L)).mono'
    gm.exp.aestronglyMeasurable (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap _)))
  change Integrable f ((P:Measure α).tilted g)
  rw [integrable_tilted_iff eg f]
  refine (fi.abs.const_mul (exp L)).mono' ((gm.exp.aestronglyMeasurable.smul fi.aestronglyMeasurable)) ?_
  filter_upwards with x
  rw [smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans (cap _))) (abs_nonneg _)


variable {α : Type*} [MeasurableSpace α] {n : ℕ} {K : ℝ}
def empirical (g : α → ℝ) (x : Fin n → α) := (∑ i, g (x i))/(n:ℝ)
variable {P : ProbabilityMeasure α} {f g : α → ℝ} {A : ℝ}

theorem iid_average [NeZero n] (fm : Measurable f) (fi : Integrable f (P : Measure α)) :
    Integrable (empirical (n:=n) f) (sample P n) ∧
    (∫ x, empirical f x ∂sample P n) = ∫ y, f y ∂(P:Measure α) := by
  have r (i : Fin n) := sample_row_preserving P i
  have i (j : Fin n) : Integrable (fun x => f (x j)) (sample P n) :=
    ((r j).integrable_comp fm.aestronglyMeasurable).mpr fi
  have e (j : Fin n) : (∫ x, f (x j) ∂sample P n) = ∫ y, f y ∂(P:Measure α) := by
    have q := integral_map (μ:=sample P n) (r j).measurable.aemeasurable
      (show AEStronglyMeasurable f _ from fm.aestronglyMeasurable)
    rw [(r j).map_eq] at q
    exact q.symm
  refine ⟨(integrable_finset_sum _ (fun j _ => i j)).div_const _,?_⟩
  unfold empirical
  rw [integral_div,integral_finset_sum _ (fun j _ => i j)]
  simp_rw [e]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]

theorem tilted_average [NeZero n] (gm : Measurable g) (cap : ∀ x, |g x| ≤ A)
    (fm : Measurable f) (fi : Integrable f (P : Measure α)) (fn : ∀ x, 0 ≤ f x)
    (e : (∫ x, f x ∂(P:Measure α)) ≤ K) :
    let Q := rowTilt P g gm cap
    Integrable (empirical (n:=n) f) (sample Q n) ∧
      (∫ x, empirical f x ∂sample Q n) ≤ exp (2*A)*K := by
  intro Q
  have i : Integrable f (Q:Measure α) := integrable_row_tilt P gm cap fi
  obtain ⟨j,v⟩ := iid_average (P:=Q) (n:=n) fm i
  exact ⟨j,v.le.trans ((tilted_expectation_bound P gm cap fi fn).trans
    (mul_le_mul_of_nonneg_left e (exp_nonneg _)))⟩


end HD44
