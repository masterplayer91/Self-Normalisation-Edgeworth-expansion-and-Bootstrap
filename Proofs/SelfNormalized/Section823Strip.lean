import SelfNormalized.Section823RunEnergy
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one sample)
open WildTangentStrip (halves iid_halves_preserving recover_halves)
set_option maxHeartbeats 1600000
variable {n k l p : ℕ} {L C e M:ℝ} {P:RowLaw p}


theorem append_meas : Measurable (fun z:Rows k p × Rows l p =>Fin.append z.1 z.2) :=by
  apply measurable_pi_lambda
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [Fin.append_left];fun_prop
  · simp only [Fin.append_right];fun_prop

theorem split_sixth [NeZero k] [NeZero l] (x:Rows k p) (y:Rows l p) :
    sixthWidth (Fin.append x y) ≤ sixthWidth x + sixthWidth y:=by
  unfold sixthWidth
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Nat.cast_add]
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have lp:0<(l:ℝ):=by exact_mod_cast NeZero.pos l
  rw [add_div,←add_assoc,add_assoc (1/(k:ℝ)^2)]
  have b:1/((k:ℝ)+l)^2≤1/(k:ℝ)^2:=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ kp.le (by linarith) 2)
  have u:(∑ i,∑ j,(x i j)^6)/((k:ℝ)+l)^3 ≤ (∑ i,∑ j,(x i j)^6)/(k:ℝ)^3:=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ kp.le (by linarith) 3)
  have v:(∑ i,∑ j,(y i j)^6)/((k:ℝ)+l)^3 ≤ (∑ i,∑ j,(y i j)^6)/(l:ℝ)^3:=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ lp.le (by linarith) 3)
  linarith only [b,u,v,show 0≤1/(l:ℝ)^2 by positivity]

def fixedStrip (P:RowLaw p) (C e:ℝ) (g:Rows k p → Rows l p → ℝ):Prop:=
  ∀ᵐ x ∂sample P k,∀r:ℝ,0≤r → (sample P l).real {y| |g x y|≤r} ≤ C*r+e

theorem fixed_to_random [NeZero k] (hm:momentBound P 6 M) (cn:0≤C) (ln:0≤L)
    {g:Rows k p → Rows l p → ℝ} (gm:Measurable (Function.uncurry g))
    (strip:fixedStrip P C e g) :
    ((sample P k).prod (sample P l)).real
       {z| |g z.1 z.2| ≤ 2*L*sixthWidth z.1} ≤ C*(2*L*((1+p*M)/(k:ℝ)^2))+e:=by
  let S: Set (Rows k p × Rows l p):={z| |g z.1 z.2| ≤ 2*L*sixthWidth z.1}
  have sm:MeasurableSet S:=measurableSet_le gm.abs
    (measurable_const.mul (sixthWidth_measurable.comp measurable_fst))
  have is:Integrable (fun x=>(sample P l).real (Prod.mk x ⁻¹' S)) (sample P k):=by
    refine (integrable_const (μ:=sample P k) (1:ℝ)).mono'
      (measurable_measure_prodMk_left (ν:=sample P l) sm).ennreal_toReal.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have eq:((sample P k).prod (sample P l)).real S=
      ∫x,(sample P l).real (Prod.mk x ⁻¹' S) ∂sample P k:=by
    unfold Measure.real
    rw [Measure.prod_apply sm,integral_toReal
      (measurable_measure_prodMk_left (ν:=sample P l) sm).aemeasurable
      (Filter.Eventually.of_forall fun _=>measure_lt_top _ _)]
  obtain ⟨wi,we⟩:=sixthWidth_mean (n:=k) P M hm
  have iw:Integrable sixthWidth (sample P k):=wi
  have i:Integrable (fun x:Rows k p=>C*(2*L*sixthWidth x)) (sample P k):=
    (iw.const_mul _).const_mul _
  refine eq.le.trans ((integral_mono_ae is (i.add (integrable_const e)) ?_).trans ?_)
  · filter_upwards [strip] with x hx
    exact hx _ (mul_nonneg (by positivity) (sixthWidth_pos x).le)
  · simp only [Pi.add_apply]
    rw [integral_add i (integrable_const _),integral_const,measureReal_univ_eq_one,
        one_smul,integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left we (by positivity)) cn) le_rfl

end SelfNormalized.TwoRunBounds
