import FittedMomentCells
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian
variable {p:ℕ}{Ω:Type*}[MeasurableSpace Ω]
def correctedScore (μ:Measure Ω)(X:Ω→Vec p)(h:ℝ)(q:Whole p)(b:Bool)(z:Ω)(j:Fin p):ℝ:=
  X z j-h*(fderiv ℝ (correctedFace b j) q) (faceLoad (centeredFaceCell μ X h z))
def baseScore (μ:Measure Ω)(X:Ω→Vec p)(h:ℝ)(S:Entries p)(a:ℝ)(z:Ω)(j:Fin p):ℝ:=
  (fderiv ℝ (fittedThreshold j) (S,a)) (quadPart (centeredFaceCell μ X h z),0)

theorem score_envelope_uniform (p:ℕ)(b:Bool){κ Λ η A W H K:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0≤K):
    ∃J:ℝ,0≤J ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    {h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(ir:∀j:ℕ,Integrable (fun w=>r w^j) μ)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b
    let Q:=baseScore μ X h S a
    (∀w j,|B w j-X w j|≤J*h*r w^2) ∧
    (∀w j,|B w j-X w j+h*Q w j|≤J*h^2*(r w^3+(∫z,r z^3 ∂μ)*r w^2)):=by
  choose d C dp c0 cb using fun j:Fin (p+1)=>corrected_taylor (B:=A) (W:=W) (H:=H) p kp Lp ep eu b j
  choose V v0 vb using fun j:Fin (p+1)=>uniform_scatter_derivative (B:=A) (W:=W) (H:=H) p kp Lp ep eu b j
  choose M m0 mb using fun j:Fin (p+1)=>uniform_mean_derivative (B:=A) (W:=W) (H:=H) p kp Lp ep eu b j
  let C₀:=∑j,(C j+V j+M j)
  have zp:0≤C₀:=sum_nonneg (fun j _=>by linarith only [c0 j,v0 j,m0 j])
  have cm(j):C j≤C₀ ∧ V j≤C₀ ∧ M j≤C₀:=by
    have z:=single_le_sum (f:=fun t=>C t+V t+M t) (fun j _=>add_nonneg (add_nonneg (c0 j) (v0 j)) (m0 j)) (mem_univ j)
    change C j+V j+M j≤C₀ at z
    exact ⟨by linarith only [z,v0 j,m0 j],by linarith only [z,c0 j,m0 j],by linarith only [z,c0 j,v0 j]⟩
  let J:=C₀*(5+K)
  refine ⟨J,by dsimp only [J];positivity,?_⟩
  intro Ω _ μ _ X r mx h hp rx ir e2 mean S a T Tcap q qgood B Q
  let Y:=centeredFaceCell μ X h
  let s:=∫v,r v^3 ∂μ
  have sp:0≤s:=integral_nonneg (fun w=>pow_nonneg (zero_le_one.trans (rx w).1) _)
  obtain ⟨yc,qc,cc,mc⟩:=fitted_cell_bounds μ X r mx hp k0 rx ir e2 mean
  let D:=fun j=>fderiv ℝ (correctedFace b j) q
  have dv(j):‖D j‖≤C₀:=((cb j q qgood).1).trans (cm j).1
  have yy(w):‖faceLoad (Y w)‖≤(3+K)*r w^2:=by
    apply (faceLoad.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (faceLoad_norm _) (norm_nonneg _)).trans ?_)
    simpa only [one_mul] using yc w
  constructor
  · intro w j
    change |(X w j-h*D j (faceLoad (Y w)))-X w j|≤_
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos hp]
    have v:=mul_le_mul (dv j) (yy w) (norm_nonneg _) zp
    have z:=mul_le_mul_of_nonneg_left (((D j).le_opNorm _).trans v) hp.le
    change h*|D j (faceLoad (Y w))|≤_ at z
    dsimp only [J];nlinarith only [z,mul_nonneg (mul_nonneg hp.le zp) (sq_nonneg (r w))]
  · intro w j
    let E:=quadPart (Y w);let F:=cubePart (Y w);let v:=meanPart (Y w)
    have qp:0≤r w:=zero_le_one.trans (rx w).1
    have w2:1≤r w^2:=one_le_pow₀ (rx w).1
    have w3:r w≤r w^3:=by nlinarith only [mul_le_mul_of_nonneg_right w2 qp]
    have ce:=vb j qgood E
    have ce':|D j (putEntries E)-Q w j|≤C₀*(h*s)*((3+K)*r w^2):=by
      apply ce.trans;exact mul_le_mul (mul_le_mul (cm j).2.1 Tcap (norm_nonneg _) zp) (qc w) (norm_nonneg _) (by positivity)
    have ct:|D j (putTensor F)|≤C₀*(h*(r w^3+s)):=by
      have eq:‖putTensor F‖=‖F‖:=by simp [putTensor,Prod.norm_def]
      apply ((D j).le_opNorm _).trans;rw [eq];exact mul_le_mul (dv j) (cc w) (norm_nonneg _) zp
    have cv:|D j (putMean v)|≤C₀*h*r w:=by
      apply (mb j S a h T qgood v).trans
      rw [abs_of_pos hp];have vn:‖v‖≤r w:=by change ‖meanPart (Y w)‖≤_;rw [mc];exact (rx w).2
      exact mul_le_mul (mul_le_mul_of_nonneg_right (cm j).2.2 hp.le) vn (norm_nonneg _) (mul_nonneg zp hp.le)
    have id:B w j-X w j+h*Q w j= -h*((D j (putEntries E)-Q w j)+D j (putTensor F)+D j (putMean v)):=by
      dsimp only [B,correctedScore];rw [split_face_load,map_add,map_add];ring
    rw [id,abs_mul,abs_neg,abs_of_pos hp]
    have cmp:|(D j (putEntries E)-Q w j)+D j (putTensor F)+D j (putMean v)|≤
      C₀*(h*s)*((3+K)*r w^2)+C₀*(h*(r w^3+s))+C₀*h*r w:=
      (abs_add ..).trans (add_le_add ((abs_add ..).trans (add_le_add ce' ct)) cv)
    apply (mul_le_mul_of_nonneg_left cmp hp.le).trans
    dsimp only [J]
    change _≤C₀*(5+K)*h^2*(r w^3+s*r w^2)
    have q1:=mul_le_mul_of_nonneg_left w3 (show 0≤C₀*h^2 by positivity)
    have q2:=mul_le_mul_of_nonneg_left w2 (show 0≤C₀*h^2*s by positivity)
    have q3:0≤K*C₀*h^2*r w^3:=by positivity
    have q4:0≤C₀*h^2*r w^3:=by positivity
    have q5:0≤C₀*h^2*s*r w^2:=by positivity
    nlinarith only [q1,q2,q3,q4,q5]

theorem score_envelope (p:ℕ)(b:Bool){κ Λ η A W H K:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0≤K):
    ∃J:ℝ,0≤J ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    {h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(ir:∀j:ℕ,Integrable (fun w=>r w^j) μ)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b
    let Q:=baseScore μ X h S a
    (∀w j,|B w j-X w j|≤J*h*r w^2) ∧
    (∀w j,|B w j-X w j+h*Q w j|≤J*h^2*(r w^3+(∫z,r z^3 ∂μ)*r w^2)):=by
  obtain ⟨J,jp,run⟩:=score_envelope_uniform p b (A:=A) (W:=W) (H:=H) kp Lp ep eu k0
  exact ⟨J,jp,fun μ _=>run μ⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.score_envelope
