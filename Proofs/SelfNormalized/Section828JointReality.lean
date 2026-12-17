import SelfNormalized.Section828JointNeg
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
variable {g h:RankPlane p→ℂ}


theorem response_weight_aux {X:Type*} [MeasurableSpace X] {μ:Measure X}
    {f v:X→ℂ} (fm:Measurable f) (fi:Integrable f μ) (vm:Measurable v) (vn:∀t,‖v t‖≤1):
    Integrable (fun t=>f t*v t) μ:=by
  refine fi.norm.mono' (fm.mul vm).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (vn _)

theorem response_sub {f q:RankPlane p→ℂ}
    (sym:∀z,h (flipNum z)=h z)
    (i:Integrable (fun u=>h u*f u) volume) (j:Integrable (fun u=>h u*q u) volume):
    (∫u,h u*((f u+f (flipNum u))/2-q u)).re=(∫u,h u*f u).re-(∫u,h u*q u).re:=by
  obtain ⟨int,e⟩:=mul_even sym i
  simp only [mul_sub]
  rw [integral_sub int j,Complex.sub_re,←e]

theorem response_raw (wh:spectralWeight volume c k n V h) (x:Rows n p):
    Integrable (fun u=>h u*rawOsc u x) volume:=by
  have vm:Continuous (fun u=>rawOsc u x):=by
    unfold rawOsc planePair
    fun_prop
  exact response_weight_aux (v:=fun u=>rawOsc u x) wh.1 (weight_int wh) vm.measurable
    (fun u=>(Complex.norm_exp_ofReal_mul_I _).le)

theorem response_gauss (wh:spectralWeight volume c k n V h) (x:Rows n p):
    Integrable (fun u=>h u*gaussOsc u x) volume:=by
  have m:Measurable (fun u=>gaussOsc u x):=by
    apply Continuous.measurable
    unfold gaussOsc scatterPhase gaussCF gaussArm rowNormal phaseS quad
    fun_prop
  refine response_weight_aux (v:=fun u=>gaussOsc u x) wh.1 (weight_int wh) m ?_
  intro u
  change ‖gaussOsc u x‖ ≤ 1
  rw [gaussOsc,scatterPhase_sum,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,gaussCF,norm_prod]
  exact Finset.prod_le_one (fun _ _=>norm_nonneg _) fun i _=>normal_norm _

theorem even_response (wh:spectralWeight volume c k n V h)
    (sym:∀z,h (flipNum z)=h z) (x:Rows n p):
    (∫u,h u*evenDiff u x).re=(synthesis volume h (point x)).re-(∫u,h u*gaussOsc u x).re:=
  response_sub (f:=fun u=>rawOsc u x) (q:=fun u=>gaussOsc u x) sym
    (response_raw wh x) (response_gauss wh x)

#print axioms even_response
end SelfNormalized.TwoRunBounds.Pop
end
