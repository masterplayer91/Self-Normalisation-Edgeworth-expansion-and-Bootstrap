import EdgeQuarticChart
import SpectralTaylor
open MeasureTheory Real Set Metric Finset
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalGaussian OperatorCylinder
inductive CubicKind | raw | quant | bias deriving DecidableEq, Fintype

def cubicValue {p}(j:CubicKind):FitState p→ℝ:=
  match j with | .raw=>rawCubic | .quant=>quantCubic | .bias=>biasCubic

theorem cubic_value_smul {p:ℕ}(j:CubicKind)(s:Entries p×ℝ)(T:Tensor3 p)(c:ℝ):
    cubicValue j (s,c • T)=c*cubicValue j (s,T):=by
  have th(i k l:Fin p):fittedThird (s,c•T) i k l=c*fittedThird (s,T) i k l:=by
    unfold fittedThird;simp only [Pi.smul_apply,smul_eq_mul];ring
  have raw:rawCubic (s,c•T)=c*rawCubic (s,T):=by
    unfold rawCubic
    simp only [th,←mul_add]
    simp_rw [show ∀x y:ℝ,x*(c*y)=c*(x*y) by intros;ring, mul_assoc c,←Finset.mul_sum]
    ring
  cases j with
  | raw=>exact raw
  | quant=>change -(rawCubic (s,c•T))/_ = c*(-rawCubic (s,T)/_);rw [raw];ring
  | bias=>
    change biasCubic (s,c•T)=_
    change biasCubic (s,c•T)=c*biasCubic (s,T)
    unfold biasCubic
    simp only [th,←mul_add]
    simp_rw [show ∀a d e f:ℝ,c*a-d*(c*e)/f=c*(a-d*e/f) by intros;ring]
    simp_rw [show ∀x y:ℝ,x*(c*y)=c*(x*y) by intros;ring,←Finset.mul_sum]
    simp_rw [show ∀x y:ℝ,x*(c*y)=c*(x*y) by intros;ring,←Finset.mul_sum]
    ring

theorem cubic_on_class {p:ℕ}{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(j:CubicKind)
    {S:Entries (p+1)}{a:ℝ}(s:(S,a)∈spectralClass (p+1) κ K η 1)(T:Tensor3 (p+1)):
    ContDiffAt ℝ 2 (cubicValue j) ((S,a),T):=by
  obtain ⟨_,ha,sy,dg,sp⟩:=s
  change ∀i,S i i=1 at dg
  let R:=Matrix.of S;let A:=factorOf R
  have g:gram A=R:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun i j=>sy j i)) kp.le sp)
  have d(i):0<S i i:=by rw [dg];norm_num
  have co:gram A=Matrix.of (CubeDensityChart.corrEntries S):=by rw [g];ext i k;change S i k=S i k/(sqrt (S i i)*sqrt (S k k));simp [dg]
  obtain ⟨r,q,b,_⟩:=cubic_coefficients_smooth 2 A S d co kp Kp (by rw [g];exact sp) ep eu ha T
  cases j with | raw=>exact r | quant=>exact q | bias=>exact b

theorem cubic_level_control {p:ℕ}{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(j:CubicKind):
    ∃C:ℝ,0<C ∧ ∀(S:Entries (p+1))(T:Tensor3 (p+1))(a b:ℝ),
    (S,a)∈spectralClass (p+1) κ K η 1→b∈Icc η (1-η)→
    |cubicValue j ((S,a),T)|≤C*‖T‖ ∧
    |cubicValue j ((S,b),T)-cubicValue j ((S,a),T)|≤C*‖T‖*|b-a|:=by
  classical
  let A:=spectralClass (p+1) κ K η 1
  let E:=A ×ˢ closedBall (0:Tensor3 (p+1)) 1
  let F:=@cubicValue (p+1) j
  have compact:IsCompact E:=(spectralClass_compact ..).prod (isCompact_closedBall _ _)
  have smooth(z:FitState (p+1))(m:z∈E):ContDiffAt ℝ 2 F z:=cubic_on_class kp Kp ep eu j m.1 z.2
  obtain ⟨C₀,c_bd⟩:=compact.exists_bound_of_continuousOn (f:=F) (fun z hz=>(smooth z hz).continuousAt.continuousWithinAt)
  obtain ⟨C₁,g_bd⟩:=compact.exists_bound_of_continuousOn (f:=fun z=>fderiv ℝ F z)
    (fun z hz=>((smooth z hz).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt)
  let C:=1+|C₀|+|C₁|
  have cp:0<C:=by dsimp [C];positivity
  have c0:C₀≤C:=by dsimp [C];linarith only [le_abs_self C₀,abs_nonneg C₁]
  have c1:C₁≤C:=by dsimp [C];linarith only [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨C,cp,?_⟩
  intro S T a b sa bc
  let U:Tensor3 (p+1):=‖T‖⁻¹ • T
  have un:‖U‖≤1:=by
    by_cases h:T=0
    · simp [U,h]
    · simp [U,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg T)),norm_ne_zero_iff.mpr h]
  have rep:‖T‖ • U=T:=by
    by_cases h:T=0
    · simp [U,h]
    · simp [U,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
  have ae:((S,a),U)∈E:=⟨sa,mem_closedBall_zero_iff.mpr un⟩
  have az:|cubicValue j ((S,a),U)|≤C:=(c_bd _ ae).trans c0
  have validLevel(t:ℝ)(tc:t∈Icc η (1-η)):(S,t)∈A:=by
    obtain ⟨sn,_,sy,sd,sp⟩:=sa
    refine ⟨?_,tc,sy,sd,sp⟩
    have v:‖S‖≤1:=(norm_fst_le (S,a)).trans sn
    have tz:‖t‖≤1:=by rw [Real.norm_eq_abs,abs_of_pos (ep.trans_le tc.1)];linarith only [tc.2,ep]
    exact max_le v tz
  let seg:=(({S}:Set (Entries (p+1))) ×ˢ Icc η (1-η)) ×ˢ ({U}:Set (Tensor3 (p+1)))
  have segm:seg⊆E:=by
    rintro ⟨⟨S',t⟩,U'⟩ ⟨⟨rfl,tc⟩,rfl⟩
    exact ⟨validLevel t tc,mem_closedBall_zero_iff.mpr un⟩
  have cnv:Convex ℝ seg:=((convex_singleton _).prod (convex_Icc ..)).prod (convex_singleton _)
  have gg:=cnv.norm_image_sub_le_of_norm_fderiv_le (f:=F) (fun x hx=>(smooth _ (segm hx)).differentiableAt (by norm_num))
    (fun x hx=>(g_bd _ (segm hx)).trans c1) (show ((S,a),U)∈seg from ⟨⟨rfl,sa.2.1⟩,rfl⟩)
    (show ((S,b),U)∈seg from ⟨⟨rfl,bc⟩,rfl⟩)
  have eq(t:ℝ):cubicValue j ((S,t),T)=‖T‖*cubicValue j ((S,t),U):=by
    conv_lhs=>rw [←rep]
    exact cubic_value_smul j _ U _
  have gp:|cubicValue j ((S,b),U)-cubicValue j ((S,a),U)|≤C*|b-a|:=by
    simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,Real.norm_eq_abs,
      max_eq_right (abs_nonneg (b-a)),max_eq_left (abs_nonneg (b-a))] using gg
  rw [eq a,eq b,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg T)]
  exact ⟨(mul_le_mul_of_nonneg_left az (norm_nonneg T)).trans_eq (mul_comm ..),
    (mul_le_mul_of_nonneg_left gp (norm_nonneg T)).trans_eq (by ring)⟩
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.cubic_level_control
