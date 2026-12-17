import CorrectedPhysicalInputs
import CorrectedResponseSize
open MeasureTheory Finset Set Real Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian EmpiricalReservoir
variable {p:ℕ}{Ω:Type*}[MeasurableSpace Ω]

theorem population_state {μ:Measure Ω}(X:Ω→Vec p)(a h:ℝ)(me:∀i,∫x,X x i ∂μ=0):
    populationFace μ X a h=(((secondRow μ X,a),cubePart (meanFaceCell μ X h)),(0,h)):=by
  ext <;> simp [populationFace,fixedFace,faceLoad,cubePart,meanFaceCell,secondRow,faceCell,me]

theorem scatter_entry_one (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(xm:Measurable X)
    (im:Integrable (fun w=>‖X w‖^2) μ)(unit:∀i,secondRow μ X i i=1)(i j:Fin p):|secondRow μ X i j|≤1:=by
  have c(w:Ω)(i:Fin p):|X w i|≤‖X w‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (X w) i
  have inn(k l:Fin p):Integrable (fun w=>X w k*X w l) μ:=im.mono' (show Measurable (fun w=>X w k*X w l) from by fun_prop).aestronglyMeasurable
    (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_mul,sq];exact mul_le_mul (c w k) (c w l) (abs_nonneg _) (norm_nonneg _)))
  have b:Integrable (fun w=>(X w i*X w i+X w j*X w j)/2) μ:=((inn i i).add (inn j j)).div_const _
  have e:(∫w,(X w i*X w i+X w j*X w j)/2 ∂μ)=1:=by
    rw [integral_div,integral_add (inn i i) (inn j j)]
    change (secondRow μ X i i+secondRow μ X j j)/2=_;rw [unit,unit];norm_num
  unfold secondRow
  apply (abs_integral_le_integral_abs ..).trans
  rw [←e]
  apply integral_mono (inn i j).abs b
  intro w;dsimp only;rw [abs_mul];nlinarith only [sq_nonneg (|X w i|-|X w j|),sq_abs (X w i),sq_abs (X w j),sq (X w i),sq (X w j)]

/-- The population point of the corrected face always lies in the fixed
working class. The cubic coordinate is capped only inside this proof. Its
bound costs a second moment and consequently does not depend on any
upper bound on the parent fourth moment. -/
theorem physical_rank_center (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(xm:Measurable X)(r:Ω→ℝ)
    {M a h κ K η:ℝ}(er:Integrable (fun x=>r x^2) μ)(e2:(∫x,r x^2 ∂μ)≤M)
    (rx:∀x,‖X x‖≤r x)(hp:0≤h)(h1:h≤1)(mean:∀i,∫x,X x i ∂μ=0)
    (unit:∀i,secondRow μ X i i=1)(sp:spectrum (Matrix.of (secondRow μ X)) κ K)
    (ep:0≤η)(level:a∈Icc η (1-η)):
    populationFace μ X a h∈faceCenters p κ K η 1 (1+M) 1:=by
  let R:=secondRow μ X
  have x2(x):‖X x‖^2≤r x^2:=pow_le_pow_left₀ (norm_nonneg _) (rx x) 2
  have X2:Integrable (fun x=>‖X x‖^2) μ:=er.mono' (xm.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact x2 x))
  have eM:0≤M:=(integral_nonneg (fun x=>sq_nonneg (r x))).trans e2
  have bR:‖R‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i=>(pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j=>scatter_entry_one μ X xm X2 unit i j))
  have bT(c:Fin (faceCount p)):|meanFaceCell μ X h c|≤1+M:=by
    let f:=fun x=>faceCell true h (X x) c
    have mf:Measurable f:=(measurable_pi_apply c).comp ((faceCell_meas true h).comp xm)
    have eb(x):|f x|≤1+r x^2:=(faceCell_control hp (X x) c).trans (by linarith only [x2 x])
    have ri:Integrable (fun x=>1+r x^2) μ:=(integrable_const _).add er
    have ai:Integrable (fun x=>|f x|) μ:=ri.mono' mf.abs.aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_abs] using eb x))
    apply (abs_integral_le_integral_abs ..).trans
    calc (∫x,|f x| ∂μ)≤∫x,1+r x^2 ∂μ:=integral_mono ai ri eb
         _≤1+M:=by rw [integral_add (integrable_const _) er,integral_const];simpa using e2
  rw [population_state X a h mean]
  have sy(i j): R i j=R j i:=by unfold R secondRow;simp only [mul_comm]
  have rt:‖(R,a)‖≤1:=by rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_nonneg (ep.trans level.1)];exact ⟨bR,by linarith only [level.2,ep]⟩
  have nt:‖cubePart (meanFaceCell μ X h)‖≤1+M:= (pi_norm_le_iff_of_nonneg (by linarith only [eM])).2 (fun i=>(pi_norm_le_iff_of_nonneg (by linarith only [eM])).2 (fun j=>(pi_norm_le_iff_of_nonneg (by linarith only [eM])).2 (fun k=>bT _)))
  exact ⟨⟨⟨rt,level,sy,unit,sp⟩,mem_closedBall_zero_iff.mpr nt⟩,⟨rfl,by constructor <;> linarith⟩⟩
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.physical_rank_center
