import SelfNormalized.Section827PopMix
import SelfNormalized.Section827PopMoments
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]
theorem six_amp (x : Fin p→ℝ) :
    rowAmp x^6 ≤ 64*(1+∑ j,|x j|^6) := by
  obtain ⟨j,h,e⟩:= Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty (fun j=>|x j|)
  have l : |x j|^6 ≤ ∑ i,|x i|^6 := Finset.single_le_sum (f:=fun i=>|x i|^6) (fun _ _=>by positivity) h
  have g : rawSize x=|x j|:=e
  rw [rowAmp,g]
  rcases le_total |x j| 1 with b|b
  · linarith only [pow_le_pow_left₀ (by positivity:0≤1+|x j|) (by linarith:1+|x j|≤1+1) 6,
      show 0≤∑ j,|x j|^6 by positivity]
  linarith only [pow_le_pow_left₀ (by positivity:0≤1+|x j|) (by linarith:1+|x j|≤|x j|+|x j|) 6,l]

theorem six_amp_int (P:RowLaw p) (M:ℝ) (hm:momentBound P 6 M) :
    let μ:Measure (Fin p→ℝ):=P
    Integrable (fun x=>rowAmp x^6) μ ∧
    (∫x,rowAmp x^6 ∂μ) ≤ 64*(1+p*M) := by
  intro μ
  have m (j:Fin p):Integrable (fun x:Fin p→ℝ=>|x j|^6) μ ∧
      (∫x,|x j|^6 ∂μ)≤M:=by
    have z:=hm j
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num] at z
    simpa only [Real.rpow_natCast] using z
  have a : Integrable (fun x=>∑ j, |x j|^6) μ:=integrable_finset_sum _ (fun j _=>(m j).1)
  have f : Integrable (fun x=>64*(1+∑ j,|x j|^6)) μ:=((integrable_const _).add a).const_mul _
  have fi : Integrable (fun x=> rowAmp x^6) μ:=by
    refine f.mono' ((measurable_const.add (raw_height_meas p)).pow_const 6).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (rowAmp_nn _) _)]
    exact six_amp x
  refine ⟨fi,(integral_mono fi f six_amp).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) a,integral_const,
    measureReal_univ_eq_one,one_smul,integral_finset_sum _ (fun j _=>(m j).1)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(m j).2)).trans_eq (by simp)


def amp6 (P:RowLaw p):ℝ:=∫x,rowAmp x^6 ∂(P:Measure (Fin p→ℝ))
def mixBudget (P:RowLaw p):ℝ:=jetConstant * amp6 P

theorem amp6_ge (hm:momentBound P 6 M):1≤amp6 P:=by
  have h:=integral_mono (integrable_const (1:ℝ)) (six_amp_int P M hm).1 (fun x=>one_le_pow₀ (amp1 x))
  simpa using h

theorem mix_budget_one (hm:momentBound P 6 M):1≤mixBudget P:=by
  exact one_le_mul_of_one_le_of_one_le jet_one (amp6_ge hm)

theorem mix_integral_bound (hm:momentBound P 6 M) {r:ℝ} (rn:0≤r) {k:ℕ} (hk:k≤6)
    {f:(Fin p→ℝ)→ℂ} (fm:Measurable f)
    (bd:∀x,‖f x‖≤jetConstant*(r*rowAmp x)^k):
    Integrable f (P:Measure (Fin p→ℝ)) ∧
    ‖∫x,f x ∂(P:Measure (Fin p→ℝ))‖ ≤mixBudget P*r^k:=by
  have bn:0≤jetConstant:=zero_le_one.trans jet_one
  have i:=((six_amp_int P M hm).1.const_mul (jetConstant*r^k))
  have h:∀x,‖f x‖≤jetConstant*r^k*rowAmp x^6:=by
    intro x
    have e:=bd x;rw [mul_pow,←mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (amp1 x) hk) (by positivity))
  refine ⟨i.mono' fm.aestronglyMeasurable (ae_of_all _ h),
    (norm_integral_le_of_norm_le i (ae_of_all _ h)).trans_eq ?_⟩
  rw [integral_const_mul];unfold mixBudget amp6;ring

#print axioms mix_integral_bound
end SelfNormalized.TwoRunBounds.Pop
end
