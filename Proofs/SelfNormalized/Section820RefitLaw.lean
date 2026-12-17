import SelfNormalized.Section820JointCharge
import SelfNormalized.Section820MidJoint
import SelfNormalized.Section820BandResult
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
theorem joint_refitted_law {M₆ b₀ b:ℝ}
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆)
    (bp:0<b) (bu:b≤1/2) (op:0<b₀) (ou:b₀≤1/2) (scale:b₀*(B+1)≤b/4) (ln:0≤L):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Section811.dataClass6 P M κ U M₆ →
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
  obtain ⟨C,cp₀,omitCost⟩:=refit_deletion (κ:=κ) wt mn an up ep bp bu op ou
  obtain ⟨K,hk,formula⟩:=paired_law b₀ rp qp wt match3 (show 0<κ/4 by positivity)
    up cp gap ep eu (show 0≤T by unfold T;positivity) bp bt ln
  refine ⟨2*(S+12+K)+(C+1),by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  have bad:=joined_regular bp sp (band n p P data.1) (middle n p P data.1)
  obtain ⟨W,w,e⟩:=formula n p P A (weaken_data data.1 kp mn) fac s sn cent
  exact joint_charge bp (by positivity) cp₀ hk bad (omitCost n p P A data fac s cent) w e

end OrdinaryWildThreeHalves.EvenFit.One
