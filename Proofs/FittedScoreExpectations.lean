import CorrectedAffineMoment
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian
variable {p:ℕ}{Ω:Type*}[MeasurableSpace Ω]
/-- The scores are centered exactly; the cubic mark uses its own fitted-parent
mean, including when the cap is active. -/
theorem score_meas_center (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(xm:Measurable X)
    (xs:∀i,Integrable (fun z=>X z i) μ)(x4:Integrable (fun z=>‖X z‖^4) μ)
    (mean:∀j,∫z,X z j ∂μ=0){h:ℝ}(hp:0≤h)(q:Whole p)(b:Bool)(S:Entries p)(a:ℝ):
    Measurable (correctedScore μ X h q b) ∧ Measurable (baseScore μ X h S a) ∧
    ∀j,∫w,correctedScore μ X h q b w j ∂μ=0:=by
  let Y:=centeredFaceCell μ X h
  let D:=fun j=>(fderiv ℝ (correctedFace b j) q).comp faceLoad
  obtain ⟨ym,yi,y0,_⟩:=capped_face_moments μ X xm x4 hp
  have measB:Measurable (correctedScore μ X h q b):=by
    apply measurable_pi_lambda;intro j
    exact ((measurable_pi_apply j).comp xm).sub (measurable_const.mul ((D j).continuous.measurable.comp ym))
  have ms:Measurable (fun y:Vec (faceCount p)=>quadPart y):=measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun j=>measurable_pi_apply _))
  refine ⟨measB,measurable_pi_lambda _ (fun j=>(fderiv ℝ (fittedThreshold j) (S,a)).continuous.measurable.comp ((ms.comp ym).prodMk measurable_const)),?_⟩
  have iyi:Integrable Y μ:=by
    apply (integrable_finset_sum univ (fun j _=>((yi j).integrable (by norm_num)).norm)).mono' ym.aestronglyMeasurable
    exact ae_of_all _ (fun w=>by
      apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun j _=>norm_nonneg (Y w j)))).2
      intro j;exact single_le_sum (fun j _=>norm_nonneg (Y w j)) (mem_univ j))
  have z:∫w,Y w ∂μ=0:=by
    ext j
    have eq: (∫w,Y w j ∂μ)=(∫w,Y w ∂μ) j:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (faceCount p)=>ℝ) j).integral_comp_comm iyi
    exact eq.symm.trans (y0 j)
  intro j
  change (∫w,X w j-h*D j (Y w) ∂μ)=0
  rw [integral_sub (xs j) (((D j).integrable_comp iyi).const_mul _),integral_const_mul,(D j).integral_comp_comm iyi,z,map_zero,mean,mul_zero,sub_zero]

/-- Primitive row moment comparison for both corrected-face algorithms on
the centered fitted-parent chart. The fourth-moment constant only occurs in
the displayed rate. -/
theorem actual_score_moment_transfer_uniform (p:ℕ)(b:Bool){κ Λ η A W H K U:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0<K):
    ∃C:ℝ,0≤C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b
    let Q:=baseScore μ X h S a
    (∀j,∫z,B z j ∂μ=0) ∧ (∀i j,|∫z,covRemainder X B Q h i j z ∂μ|≤C*h^2*(∫z,r z^4 ∂μ)) ∧
    (∀i j k,h*|∫z,cubicRemainder X B i j k z ∂μ|≤C*h^2*(∫z,r z^4 ∂μ)):=by
  obtain ⟨J,j0,e⟩:=score_envelope_uniform p b (A:=A) (W:=W) (H:=H) kp Lp ep eu k0.le
  let C:=max (J^2+2*J*(1+K)) (3*J*(1+J*U)^2)
  refine ⟨C,(show 0≤J^2+2*J*(1+K) by positivity).trans (le_max_left ..),?_⟩
  intro Ω _ μ _ X r mx mr h hp rx cap e2 mean S a T tc q qg B Q
  have ir(k:ℕ):Integrable (fun w=>r w^k) μ:=by
    apply (integrable_const (μ:=μ) ((U/h)^k)).mono' (mr.pow_const k).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans (rx w).1) _)];exact pow_le_pow_left₀ (zero_le_one.trans (rx w).1) ((le_div_iff₀ hp).2 (by simpa [mul_comm] using cap w)) _)
  have x4:Integrable (fun w=>‖X w‖^4) μ:=(ir 4).mono' (mx.norm.pow_const (4:ℕ)).aestronglyMeasurable
    (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)];exact pow_le_pow_left₀ (norm_nonneg _) (rx w).2 4))
  have ix(j):Integrable (fun w=>X w j) μ:=(ir 1).mono' ((measurable_pi_apply j).comp mx).aestronglyMeasurable
    (ae_of_all _ (fun w=>by rw [pow_one];exact (norm_le_pi_norm _ _).trans (rx w).2))
  obtain ⟨bm,qm,b0⟩:=score_meas_center μ X mx ix x4 mean hp.le q b S a
  obtain ⟨d,rem⟩:=e μ X r mx hp rx ir e2 mean tc qg
  obtain ⟨ca,cu⟩:=affine_moment_transfer μ r X B Q mr mx bm qm hp j0 k0 (fun w=>(rx w).1) cap
    (fun w j=>(abs_coord _ _).trans (rx w).2) e2 d rem
  have mm:0≤∫z,r z^4 ∂μ:=integral_nonneg (fun _=>by positivity)
  refine ⟨b0,fun i j=>(ca i j).trans ?_,fun i j k=>(cu i j k).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg h)) mm
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg h)) mm

theorem actual_score_moment_transfer (p:ℕ)(b:Bool){κ Λ η A W H K U:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0<K):
    ∃C:ℝ,0≤C ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b
    let Q:=baseScore μ X h S a
    (∀j,∫z,B z j ∂μ=0) ∧ (∀i j,|∫z,covRemainder X B Q h i j z ∂μ|≤C*h^2*(∫z,r z^4 ∂μ)) ∧
    (∀i j k,h*|∫z,cubicRemainder X B i j k z ∂μ|≤C*h^2*(∫z,r z^4 ∂μ)):=by
  obtain ⟨J,jp,run⟩:=actual_score_moment_transfer_uniform p b (A:=A) (W:=W) (H:=H) (U:=U) kp Lp ep eu k0
  exact ⟨J,jp,fun μ _=>run μ⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.actual_score_moment_transfer
