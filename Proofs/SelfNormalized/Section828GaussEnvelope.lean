import SelfNormalized.Section828GaussBase
import SelfNormalized.Section828JointBounds
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

theorem product_envelope {X:Type*} [MeasurableSpace X] {μ:Measure X}
    {g f:X→ℂ} {W:X→ℝ} {D:ℝ}
    (gm:Measurable g) (fm:Measurable f)
    (i:Integrable (fun z=>‖g z‖*W z) μ) (bd:∀z,‖f z‖≤D*W z):
    Integrable (fun z=>g z*f z) μ:=by
  refine (i.const_mul D).mono' (gm.mul fm).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (bd z) (norm_nonneg _)).trans_eq (mul_left_comm ..)

theorem eval_meas {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f:Y→X→ℂ} (h:Measurable (fun v:X×Y=>f v.2 v.1)) (x:X):
    Measurable (fun y=>f y x):=
  h.comp (measurable_const.prodMk measurable_id)

variable [NeZero n] [NeZero p] {g:RankPlane p→ℂ}

theorem mark_integrable (wt:spectralWeight volume c m n U g) (x:Rows n p):
    Integrable (fun z=>g z*markJet z x):=
  product_envelope (W:=fun z=>freqAmp z^12) (D:=((n.choose 1:ℝ)+(n.choose 2:ℝ))*shieldAll x)
    wt.1 (eval_meas (f:=markJet) (markJet_cont n p).measurable x) wt.2.1 (fun z=>markJet_envelope z x)

theorem gauss_integrable (wt:spectralWeight volume c m n U g) (x:Rows n p):
    Integrable (fun z=>g z*gaussOsc z x):=by
  have h:=eval_meas (f:=gaussOsc) (gaussOsc_cont n p).measurable x
  refine (gaussWeight_int x wt).norm.mono' (wt.1.mul h).aestronglyMeasurable ?_
  filter_upwards with z
  rw [gaussOsc,norm_mul,norm_mul,scatterPhase_sum,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul]

#print axioms mark_integrable
#print axioms gauss_integrable
end SelfNormalized.TwoRunBounds.Pop
end
