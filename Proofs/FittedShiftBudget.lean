import ParentScorePrice
import CubicLevelControl
open MeasureTheory Set Real Filter Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder

theorem chosen_homogeneous {p}(b:Bool)(s:Entries p×ℝ)(T:Tensor3 p)(g:ℝ):
  chosenShift b (s,g • T)=g*chosenShift b (s,T):=by
  have q:=cubic_value_smul CubicKind.quant s T g
  have v:=cubic_value_smul CubicKind.bias s T g
  change quantCubic (s,g•T)=g*quantCubic (s,T) at q
  change biasCubic (s,g•T)=g*biasCubic (s,T) at v
  cases b
  · exact q
  · change quantCubic (s,g•T)-biasCubic (s,g•T)/fittedDensity s=_
    rw [q,v];change _=g*(quantCubic (s,T)-biasCubic (s,T)/fittedDensity s);ring

theorem loc_budget {p:ℕ}(b:Bool){κ K η B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2):
   ∃L:ℝ,0<L ∧ ∀(s:Entries (p+1)×ℝ),s∈spectralClass (p+1) κ K η B→
      |upperScatterRadius s|≤L ∧ ∀T:Tensor3 (p+1),|chosenShift b (s,T)|≤L*‖T‖ ∧ |biasCubic (s,T)|≤L*‖T‖:=by
  let V:=spectralClass (p+1) κ K η B
  let D:=V ×ˢ closedBall (0:Tensor3 (p+1)) 1
  have kc:IsCompact V:=spectralClass_compact (p+1) κ K η B
  have kd:IsCompact D:=kc.prod (isCompact_closedBall (0:Tensor3 (p+1)) 1)
  have sm(s:Entries (p+1)×ℝ)(m:Tensor3 (p+1))(hs:s∈V):
      ContinuousAt upperScatterRadius s ∧ ContinuousAt (chosenShift b) (s,m) ∧ ContinuousAt biasCubic (s,m):=by
    obtain ⟨_,lev,sy,unit,sp⟩:=hs
    let R:=Matrix.of s.1;let A:=factorOf R
    have g:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun i j=>sy j i)) kp.le sp)
    have pos(i):0<s.1 i i:=by rw [unit];norm_num
    have eq:gram A=Matrix.of (CubeDensityChart.corrEntries s.1):=by
      rw [g];ext i j;change s.1 i j=s.1 i j/(sqrt (s.1 i i)*sqrt (s.1 j j));simp [unit]
    have sa:spectrum (gram A) κ K:=g.symm ▸ sp
    have z:=(scatterRadius_smooth 1 (by decide) A s.1 pos eq kp Kp sa ep eu lev).1.continuousAt
    obtain ⟨_,q,v,d⟩:=cubic_coefficients_smooth 1 A s.1 pos eq kp Kp sa ep eu lev m
    exact ⟨z,by cases b <;> first | exact q.continuousAt | exact d.continuousAt,v.continuousAt⟩
  obtain ⟨L₀,z0⟩:=kc.exists_bound_of_continuousOn (f:=upperScatterRadius) (fun s hs=>(sm s 0 hs).1.continuousWithinAt)
  obtain ⟨L₁,z1⟩:=kd.exists_bound_of_continuousOn (f:=fun s:FitState (p+1)=>chosenShift b s) (fun s hs=>(sm s.1 s.2 hs.1).2.1.continuousWithinAt)
  obtain ⟨L₂,z2⟩:=kd.exists_bound_of_continuousOn (f:=fun s:FitState (p+1)=>biasCubic s) (fun s hs=>(sm s.1 s.2 hs.1).2.2.continuousWithinAt)
  let L:=1+|L₀|+|L₁|+|L₂|
  have zz:L₀≤L:=by dsimp [L];linarith only [le_abs_self L₀,abs_nonneg L₁,abs_nonneg L₂]
  have zo:L₁≤L:=by dsimp [L];linarith only [le_abs_self L₁,abs_nonneg L₀,abs_nonneg L₂]
  have zt:L₂≤L:=by dsimp [L];linarith only [le_abs_self L₂,abs_nonneg L₀,abs_nonneg L₁]
  refine ⟨L,by dsimp [L];positivity,?_⟩
  intro s hs;refine ⟨(z0 s hs).trans zz,?_⟩;intro T
  let U:=‖T‖⁻¹ • T
  have un:‖U‖≤1:=by
    by_cases h:T=0
    · simp [U,h]
    · simp [U,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg T)),norm_ne_zero_iff.mpr h]
  have rep:‖T‖ • U=T:=by
    by_cases h:T=0
    · simp [U,h]
    · simp [U,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
  have gp:(s,U)∈D:=⟨hs,mem_closedBall_zero_iff.mpr un⟩
  have pv:=chosen_homogeneous b s U ‖T‖
  have pb:=cubic_value_smul CubicKind.bias s U ‖T‖
  change biasCubic (s,‖T‖•U)=‖T‖*biasCubic (s,U) at pb
  rw [rep] at pv pb
  rw [pv,pb,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg T)]
  constructor
  · exact (mul_le_mul_of_nonneg_left ((z1 _ gp).trans zo) (norm_nonneg T)).trans_eq (mul_comm ..)
  · exact (mul_le_mul_of_nonneg_left ((z2 _ gp).trans zt) (norm_nonneg T)).trans_eq (mul_comm ..)

#print axioms loc_budget
end SelfNormalized.EmpiricalPrice
