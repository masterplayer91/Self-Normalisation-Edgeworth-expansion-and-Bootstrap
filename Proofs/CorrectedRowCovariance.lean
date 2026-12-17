import FittedScoreExpectations
import DiagonalBoxWords
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}

def secondRow (μ:Measure Ω)(X:Ω→Vec p)(i j:Fin p):ℝ:=∫z,X z i*X z j ∂μ
def thirdRow (μ:Measure Ω)(X:Ω→Vec p)(i j k:Fin p):ℝ:=∫z,X z i*X z j*X z k ∂μ
def covFirst (μ:Measure Ω)(X Q:Ω→Vec p)(i j:Fin p):ℝ:=
  ∫z,X z i*Q z j+Q z i*X z j ∂μ

theorem decode_score_integrals (μ:Measure Ω)[IsProbabilityMeasure μ](X B Q:Ω→Vec p)
    (fX:∀j,MemLp (fun z=>X z j) ∞ μ)(fB:∀j,MemLp (fun z=>B z j) ∞ μ)(fQ:∀j,MemLp (fun z=>Q z j) ∞ μ)(h:ℝ):
    (∀i j,(∫z,covRemainder X B Q h i j z ∂μ)=secondRow μ B i j-secondRow μ X i j+h*covFirst μ X Q i j) ∧
    (∀i j k,(∫z,cubicRemainder X B i j k z ∂μ)=thirdRow μ B i j k-thirdRow μ X i j k):=by
  have prod {f g:Ω→ℝ}(fi:MemLp f ∞ μ)(gi:MemLp g ∞ μ):MemLp (fun z=>f z*g z) ∞ μ:=gi.mul' fi
  have int {f:Ω→ℝ}(fi:MemLp f ∞ μ):Integrable f μ:=fi.integrable le_top
  constructor
  · intro i j;unfold covRemainder secondRow covFirst
    have a:=int (prod (fB i) (fB j));have x:=int (prod (fX i) (fX j))
    have v:=int (prod (fX i) (fQ j));have w:=int (prod (fQ i) (fX j))
    rw [integral_add (f:=fun z=>B z i*B z j-X z i*X z j) (g:=fun z=>h*(X z i*Q z j+Q z i*X z j)) (a.sub x) ((v.add w).const_mul _),
      integral_sub a x,integral_const_mul]
  · intro i j k;unfold cubicRemainder thirdRow
    rw [integral_sub (int (prod (prod (fB i) (fB j)) (fB k))) (int (prod (prod (fX i) (fX j)) (fX k)))]

theorem score_top (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(mx:Measurable X){R h:ℝ}(hp:0<h)
    (rx:∀w,‖X w‖≤R)(q:Whole p)(b:Bool)(S:Entries p)(a:ℝ):
    (∀i,MemLp (fun w=>X w i) ∞ μ) ∧ (∀i,MemLp (fun w=>correctedScore μ X h q b w i) ∞ μ) ∧
    (∀i,MemLp (fun w=>baseScore μ X h S a w i) ∞ μ):=by
  let Y:=centeredFaceCell μ X h
  let K:=1+R^2
  have kp:0≤K:=by dsimp only [K];positivity
  have ymeas:Measurable Y:=((faceCell_meas true h).comp mx).sub measurable_const
  have bd(w)(j):|faceCell true h (X w) j|≤K:=(faceCell_control hp.le _ _).trans
    (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (rx w) _) _)
  have my(j):Measurable (fun w=>faceCell true h (X w) j):=(measurable_pi_apply j).comp ((faceCell_meas true h).comp mx)
  have ycap(w):‖Y w‖≤2*K:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro j
    have int:Integrable (fun v=>|faceCell true h (X v) j|) μ:=(integrable_const (μ:=μ) K).mono' (my j).abs.aestronglyMeasurable
      (ae_of_all _ (fun v=>by rw [Real.norm_eq_abs,abs_abs];exact bd v j))
    have ex:|meanFaceCell μ X h j|≤K:=(abs_integral_le_integral_abs ..).trans
      ((integral_mono int (integrable_const K) (fun v=>bd v j)).trans_eq (by simp))
    change |faceCell true h (X w) j-meanFaceCell μ X h j|≤_
    exact (abs_sub ..).trans (by linarith only [ex,bd w j])
  refine ⟨fun i=>MemLp.of_bound (((measurable_pi_apply i).comp mx).aestronglyMeasurable) R
    (ae_of_all _ (fun w=>(norm_le_pi_norm _ i).trans (rx w))),?_,?_⟩
  · intro j
    let D:Vec (faceCount p)→L[ℝ]ℝ:=(fderiv ℝ (correctedFace b j) q).comp faceLoad
    apply MemLp.of_bound (((measurable_pi_apply j).comp mx).sub (measurable_const.mul (D.continuous.measurable.comp ymeas))).aestronglyMeasurable
      (R+h*(‖D‖*(2*K)))
    refine ae_of_all _ ?_;intro w
    change |X w j-h*(D (Y w))|≤_
    apply (abs_sub ..).trans;rw [abs_mul,abs_of_pos hp]
    exact add_le_add ((abs_coord _ _).trans (rx w)) (mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ycap w) (norm_nonneg _))) hp.le)
  · intro j;let D:=fderiv ℝ (fittedThreshold j) (S,a)
    have qm:Measurable (fun y:Vec (faceCount p)=>quadPart y):=measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun j=>measurable_pi_apply _))
    apply MemLp.of_bound (D.continuous.measurable.comp ((qm.comp ymeas).prodMk measurable_const)).aestronglyMeasurable (‖D‖*(2*K))
    refine ae_of_all _ ?_;intro w
    apply (D.le_opNorm _).trans
    have qn:‖quadPart (Y w)‖≤‖Y w‖:=by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro i;apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro j
      exact norm_le_pi_norm (Y w) (faceSlot p (.inl (i,j)))
    exact mul_le_mul_of_nonneg_left (by simpa [Prod.norm_def] using qn.trans (ycap w)) (norm_nonneg _)

theorem corrected_row_covariance_uniform (p:ℕ)(b:Bool){κ Λ η A W H K U:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0<K):
    ∃C:ℝ,0≤C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b
    let Q:=baseScore μ X h S a
    (∀j,∫z,B z j ∂μ=0) ∧ (∀i j,|secondRow μ B i j-secondRow μ X i j+h*covFirst μ X Q i j|≤
       C*h^2*(∫z,r z^4 ∂μ)) ∧
    (∀i j k,h*|thirdRow μ B i j k-thirdRow μ X i j k|≤C*h^2*(∫z,r z^4 ∂μ)):=by
  obtain ⟨C,cp,price⟩:=actual_score_moment_transfer_uniform p b (A:=A) (W:=W) (H:=H) (U:=U) kp Lp ep eu k0
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ X r mx mr h hp rx cap e2 mean S a T tc q qg B Q
  obtain ⟨bm,cv,sk⟩:=price μ X r mx mr hp rx cap e2 mean tc qg
  obtain ⟨Xt,Bt,Qt⟩:=score_top μ X mx hp (fun w=>(rx w).2.trans ((le_div_iff₀ hp).2 (by simpa only [mul_comm] using cap w))) q b S a
  obtain ⟨c2,c3⟩:=decode_score_integrals μ X B Q Xt Bt Qt h
  exact ⟨bm,fun i j=>(c2 i j) ▸ cv i j,fun i j k=>(c3 i j k) ▸ sk i j k⟩

theorem corrected_row_covariance (p:ℕ)(b:Bool){κ Λ η A W H K U:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0<K):
    ∃C:ℝ,0≤C ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b
    let Q:=baseScore μ X h S a
    (∀j,∫z,B z j ∂μ=0) ∧ (∀i j,|secondRow μ B i j-secondRow μ X i j+h*covFirst μ X Q i j|≤
       C*h^2*(∫z,r z^4 ∂μ)) ∧
    (∀i j k,h*|thirdRow μ B i j k-thirdRow μ X i j k|≤C*h^2*(∫z,r z^4 ∂μ)):=by
  obtain ⟨J,jp,run⟩:=corrected_row_covariance_uniform p b (A:=A) (W:=W) (H:=H) (U:=U) kp Lp ep eu k0
  exact ⟨J,jp,fun μ _=>run μ⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.corrected_row_covariance
