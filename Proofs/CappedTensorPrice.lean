import MovingResponsePrices
import JointRankFaces
import ParentScorePrice
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian
variable {p:ℕ}{Ω:Type*}[MeasurableSpace Ω]

theorem fitted_capped_state (μ:Measure Ω)(X:Ω→Vec p)(a h:ℝ)(mean:∀i,∫z,X z i ∂μ=0):
    populationFace μ X a h=(((secondRow μ X,a),cubePart (meanFaceCell μ X h)),(0,h)):=by
  unfold populationFace fixedFace
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · funext i j
        change 0+ (∫z,faceCell true h (X z) (faceSlot p (.inl (i,j))) ∂μ)=_
        simp [faceCell,secondRow]
      · simp [faceLoad]
    · funext i j k
      simp [faceLoad,cubePart]
  · apply Prod.ext
    · funext i
      change 0+(∫z,faceCell true h (X z) (faceSlot p (.inr (.inr i))) ∂μ)=0
      simpa [faceCell] using mean i
    · simp [faceLoad]

theorem fitted_corner_exact (μ:Measure Ω)(X:Ω→Vec p)(a h:ℝ)(b:Bool)(mean:∀i,∫z,X z i ∂μ=0)
    (diag:∀i,secondRow μ X i i=1):
    fittedCorner b μ X a h=fun _=>upperScatterRadius (secondRow μ X,a)+chosenShift b ((secondRow μ X,a),cubePart (meanFaceCell μ X h)):=by
  funext j
  unfold fittedCorner correctedFace
  rw [fitted_capped_state μ X a h mean,center_base]
  cases b <;>simp [chosenShift,diag]

/-- The only changed coordinates in the retained row are cubic. Their
discarded component has expectation at most h² E r⁴, uniformly in the parent. -/
theorem capped_tensor_price (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(r:Ω→ℝ)(mx:Measurable X)(mr:Measurable r)
    {h U K:ℝ}(hp:0<h)(kp:0<K)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)(e2:(∫w,r w^2 ∂μ)≤K):
    let T:=cubePart (meanFaceCell μ X h)
    ‖T‖≤h*(∫w,r w^3 ∂μ) ∧ ‖T-h • thirdRow μ X‖≤h^2*(∫w,r w^4 ∂μ):=by
  intro T
  obtain ⟨ir,s0,be,_,_⟩:=radial_prices μ X r mx mr hp kp rx cap e2
  have rp(w):0≤r w:=(zero_le_one.trans (rx w).1)
  have ac(w)(i):|X w i|≤r w:=(abs_coord _ _).trans (rx w).2
  have bnd(w)(i j k:Fin p):|X w i*X w j*X w k|≤r w^3:=by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (ac w i) (ac w j) (abs_nonneg _) (rp w)) (ac w k) (abs_nonneg _) (mul_nonneg (rp w) (rp w))).trans_eq (by ring)
  have wgh(i j k:Fin p)(w):|h*X w i*X w j*X w k|≤h*r w^3:=by
    rw [show h*X w i*X w j*X w k=h*(X w i*X w j*X w k) by ring,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (bnd w i j k) hp.le
  let cell(i j k:Fin p)(w:Ω):=faceCell true h (X w) (faceSlot p (.inr (.inl (i,j,k))))
  have cellform(i j k)(w):cell i j k w=if 1<h*‖X w‖ then 0 else h*X w i*X w j*X w k:=by simp [cell,faceCell]
  have cellbd(i j k)(w):|cell i j k w|≤h*r w^3:=by
    rw [cellform];split
    · rw [abs_zero];exact mul_nonneg hp.le (pow_nonneg (rp w) _)
    · exact wgh i j k w
  have mc(i j k):Measurable (cell i j k):=(measurable_pi_apply _).comp ((faceCell_meas true h).comp mx)
  have ic(i j k):Integrable (cell i j k) μ:=((ir 3).const_mul h).mono' (mc i j k).aestronglyMeasurable (ae_of_all _ (cellbd i j k))
  have mi(i j k:Fin p):Measurable (fun w=>X w i*X w j*X w k):=by fun_prop
  have ix(i j k):Integrable (fun w=>X w i*X w j*X w k) μ:=(ir 3).mono' (mi i j k).aestronglyMeasurable (ae_of_all _ (fun w=>bnd w i j k))
  have delta(i j k:Fin p)(w:Ω):|cell i j k w-h*(X w i*X w j*X w k)|≤h^2*r w^4:=by
    rw [cellform];split
    · rename_i tail
      rw [zero_sub,abs_neg,abs_mul,abs_of_pos hp]
      have rr:1≤h*r w:=tail.le.trans (mul_le_mul_of_nonneg_left (rx w).2 hp.le)
      calc h*|X w i*X w j*X w k|≤h*r w^3:=mul_le_mul_of_nonneg_left (bnd w i j k) hp.le
           _≤(h*r w)*(h*r w^3):=by simpa using mul_le_mul_of_nonneg_right rr (mul_nonneg hp.le (pow_nonneg (rp w) 3))
           _=_:=by ring
    · rw [show h*X w i*X w j*X w k=h*(X w i*X w j*X w k) by ring,sub_self,abs_zero];positivity
  constructor
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp.le s0)).2;intro i
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp.le s0)).2;intro j
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp.le s0)).2;intro k
    change |∫w,cell i j k w ∂μ|≤_
    exact (abs_integral_le_integral_abs ..).trans ((integral_mono (ic i j k).abs ((ir 3).const_mul h) (cellbd i j k)).trans_eq (integral_const_mul ..))
  · apply (pi_norm_le_iff_of_nonneg be).2;intro i;apply (pi_norm_le_iff_of_nonneg be).2;intro j
    apply (pi_norm_le_iff_of_nonneg be).2;intro k
    change |(∫w,cell i j k w ∂μ)-h*(∫w,X w i*X w j*X w k ∂μ)|≤_
    rw [←integral_const_mul,←integral_sub (ic i j k) ((ix i j k).const_mul h)]
    exact (abs_integral_le_integral_abs ..).trans ((integral_mono ((ic i j k).sub ((ix i j k).const_mul h)).abs ((ir 4).const_mul _) (delta i j k)).trans_eq (integral_const_mul ..))
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fitted_corner_exact
#print axioms SelfNormalized.EmpiricalReservoir.capped_tensor_price
