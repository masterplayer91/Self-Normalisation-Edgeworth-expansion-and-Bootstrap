import SelfNormalized.Section822OneRefit
import SelfNormalized.Section822OneJoint
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

/-- Joint re-fit expansion under the centered resampling law.
All positive thresholds above the anchor in the specified window share
one random majorant. Neither the CDF nor the resampling law is modified. -/
theorem joint_refitted_law4 {b₀ b:ℝ}
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M)
    (bp:0<b) (bu:b≤1/2) (op:0<b₀) (ou:b₀≤1/2) (scale:b₀*(B+1)≤b/4) (ln:0≤L):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) V (C*(logSize n p^3/n)) ∧
    ∀x w,∀t:ℝ,0<t → s≤t → 1≤L*√(logSize n p) → |t|≤L*√(logSize n p) →
        2*(((1/(κ/4))/(κ/4))*t^2+1) ≤ (L*√(logSize n p))^2 →
        |leftFit ν (resample x w) t-clippedFormula P A b (bandProxy b₀ b x w) t| ≤ V (x,w):=by
  have bt:b≤1:=by linarith
  have ot:b₀≤1:=by linarith
  let T:=M+B^4*M
  obtain ⟨Q,qp,middle⟩:=both_good_mid (κ:=κ) (K:=U) wt mn bp bt op scale
  obtain ⟨R,rp,bd⟩:=refit_band (U:=U) wt mn kp bp bt op ot scale
    (show B^4*M≤T from le_add_of_nonneg_left mn)
  obtain ⟨S,sp,band⟩:=bd R le_rfl
  obtain ⟨C,cp₀,omitCost⟩:=refit_deletion4 (κ:=κ) wt mn up ep bp bu op ou
  obtain ⟨K,hk,formula⟩:=paired_law b₀ rp qp wt match3 (show 0<κ/4 by positivity)
    up cp gap ep eu (show 0≤T by unfold T;positivity) bp bt ln
  refine ⟨2*(S+12+K)+(C+1),by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  have bad:=joined_regular bp sp (band n p P data) (middle n p P data)
  obtain ⟨W,w,e⟩:=formula n p P A (weaken_data data kp mn) fac s sn cent
  exact joint_charge4 bp (by positivity) cp₀ hk bad (omitCost n p P A data fac s cent) w e

/-- Both ranks on their common probability space. The two thresholds can
differ and may depend on both the sample and the first multiplier vector.
The error bound includes all discarded columns in both passes. -/
theorem two_pass4 {b₀ b:ℝ}
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M)
    (bp:0<b) (bu:b≤1/2) (op:0<b₀) (ou:b₀≤1/2) (scale:b₀*(B+1)≤b/4) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) V (C*(logSize n p^3/n)) ∧
    ∀x w,∀t q:ℝ,0<t → s≤t → |t|≤L*√(logSize n p) →
      0<q → s≤q → |q|≤L*√(logSize n p) →
      |leftFit ν x t-clippedFormula P A b₀ x t|+
      |leftFit ν (resample x w) q-clippedFormula P A b (bandProxy b₀ b x w) q| ≤ V (x,w):=by
  obtain ⟨H,hp,h⟩:=fitted_projected4 wt match3 kp up cp gap ep eu mn op ou L
  obtain ⟨K,hk,k⟩:=joint_refitted_law4 wt match3 kp up cp gap ep eu mn bp bu op ou scale
    (show 0≤passCap (κ/4) L from sqrt_nonneg _)
  refine ⟨H+K,by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨W,cw,f⟩:=h n p P A data fac s sn cent
  obtain ⟨Y,cy,g⟩:=k n p P A data fac s sn cent
  refine ⟨fun z=>W z.1+Y z,by rw [add_mul];exact (lift_charge (sample ν n) cw).add cy,?_⟩
  intro x w t q tp st tu qp sq qu
  obtain ⟨i,j,l⟩:=pass_bounds (show 0<κ/4 by positivity) (logSize_ge_one n p) qu
  exact add_le_add (f x t tp st tu) (g x w q qp sq i j l)


#print axioms two_pass4

end OrdinaryWildThreeHalves.EvenFit.One
