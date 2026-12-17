import FixedTangentMeasure
import ProjectionGaussian
noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments CutProjection RowCoefficient OperatorCylinder
open scoped BigOperators Topology

/-- One-coordinate tilt at the cutoff of the largest face. No independence
inside a row is used. A polynomial in the threshold suffices here. -/
theorem largest_tilt (p:ℕ) {M κ K:ℝ}(m0:0≤M)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,1≤C ∧ ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(j:Fin p)(t H q:ℝ),
      3≤q→q≤4→momentBound P q M→standardRows P→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
      0≤t→t≤H→1≤H→H≤(n:ℝ)^(1/64:ℝ)→
      let r:=(sqrt n)⁻¹;let τ:=(r*H)⁻¹
      (∫x,exp (tangentVector (fun _=>τ) (fun _=>t) r x j) ∂(P:Measure (Vec p)))^n≤C*H^8:=by
  let U:=exp (K*((1:ℕ):ℝ)/2)*(2*exp 1+1)*finalCost 1 M
  let B:=contourMoment 1 M K
  have up:0≤U:=by dsimp [U,finalCost,rowPrefactor,coeffCost];positivity
  have bp:0≤B:=by dsimp [B,contourMoment];positivity
  refine ⟨1+U+B,by linarith,?_⟩
  filter_upwards [fixed_central_band 1 (by decide) m0 kp Kp,eventually_ge_atTop 1] with n central n1
  intro P A j t H q q3 q4 mom std spec fac tn th h1 hmax r τ
  have nn:1≤(n:ℝ):=by exact_mod_cast n1
  have np:0<(n:ℝ):=by linarith
  have rp:0<r:=by dsimp [r];positivity
  have r1:r≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt nn)
  let e:Fin 1↪Fin p:=⟨fun _=>j,fun _ _ _=>Subsingleton.elim _ _⟩
  let Q:=lowerLaw P e 1
  have sign(i:Fin 1):(1:Vec 1) i*(1:Vec 1) i=1:=by simp
  obtain ⟨F,ff,_⟩:=existsLowerFactor P A e 1 fac
  have mo:=momentLower P e 1 sign mom
  have st:=standardLower P e 1 sign std
  have sp:=spectralLower P e 1 sign spec
  let h:Vec 1:=fun _=>t
  have ht(i:Fin 1):0≤h i ∧ h i≤H:=⟨tn,th⟩
  have lo:=central Q F h 0 q H q3 q4 mo st sp ff ht h1 hmax (by simpa using one_le_rpow nn (show 0≤(1/64:ℝ) by norm_num))
  change ‖tangentTransform n Q τ r h 0-frozenTransform Q r h 0‖≤U*(n:ℝ)^(1-q/2)*H^8*(1+sqrt (∑i,(0:Vec 1) i^2))^8*exp (-κ*(∑i,(0:Vec 1) i^2)/2) at lo
  have ref:=frozen_envelope (by decide : 0<1) Q F h 0 q3 m0 kp Kp rp.le r1 h1 ht mo st sp ff
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),sum_const_zero,sqrt_zero,add_zero,one_pow,mul_one,mul_zero,zero_div,exp_zero] at lo ref
  have br:(n:ℝ)^(1-q/2)≤1:=rpow_le_one_of_one_le_of_nonpos nn (by linarith)
  have ra:=sub_le_iff_le_add.mp (norm_sub_norm_le (tangentTransform n Q τ r h 0) (frozenTransform Q r h 0))
  have ue:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_right up br) (show 0≤H^8 by positivity)
  have be:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 3≤8)) bp
  change ‖frozenTransform Q r h 0‖≤B*H^3 at ref
  have bound:‖tangentTransform n Q τ r h 0‖≤(1+U+B)*H^8:=by nlinarith only [ra,lo,ref,ue,be,show 0≤H^8 by positivity]
  rw [tangent_zero] at bound
  apply le_trans _ bound;apply le_of_eq;congr 1
  let f:=fun y:Vec 1=>exp (cutPhase univ τ (fun i=>r*(1:Vec 1) i) (fun i=> -(r^2)*(1:Vec 1) i*h i/2) y)
  have fm:Measurable f:=(cutPhase_measurable ..).exp
  change _=∫y,f y ∂(lowerLaw P e 1:Measure (Vec 1))
  rw [mappedIntegral P e 1 f fm]
  apply integral_congr_ae;apply ae_of_all;intro x
  dsimp only [f,cutPhase,tangentVector,h,selectOriented,e]
  simp only [Fin.sum_univ_one,Pi.one_apply,one_mul,mul_one,Function.Embedding.coeFn_mk]
  congr 1;ring
end SelfNormalized.FixedDimension
