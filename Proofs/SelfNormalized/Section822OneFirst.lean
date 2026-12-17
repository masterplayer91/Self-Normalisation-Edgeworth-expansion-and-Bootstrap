import SelfNormalized.Section821OneEnvelope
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

theorem fitted_projected4 {b:ℝ} (wt:weightClass ν B) (match3:Matches ν)
    (kp:0<κ) (up:0<U) (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2)
    (mn:0≤M) (bp:0<b) (bu:b≤1/2) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p→ℝ, Charge (sample P n) V (C*(logSize n p^3/n)) ∧
    ∀x,∀t:ℝ,0<t → s≤t → |t|≤L*√(logSize n p) →
        |leftFit ν x t-clippedFormula P A b x t| ≤ V x:=by
  obtain ⟨C,hc,law⟩:=uniform_one_sided wt match3 kp up cp gap ep eu mn bp (by linarith)
    (show 0≤passCap κ L from sqrt_nonneg _)
  obtain ⟨D,hd,deletion⟩:=ordinary_fitted_central_deletion (M:=M) (κ:=κ) (B:=B) bp bu up (half_pos ep)
  refine ⟨D+2*C,by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨E,W,bad,cw,h⟩:=law n p P A data fac s sn cent
  obtain ⟨V,cv,dom,ex⟩:=charge_bad bad cw
  have de:= (deletion n p P ν A data wt fac (fun _=>s) (fun _=>s)
    (fun _=>⟨(Move.central_abs A ep cent).1,(Move.central_abs A ep cent).1⟩)).1
  have ch:=missed_charge (n:=n) P ν b s
  have hde:Charge (sample P n) (missed ν b s) (D*(logSize n p^3/n)):=by
    rw [←rate_squared]
    exact ⟨ch.meas,ch.nn,ch.int,ch.est.trans (de.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hd))⟩
  rw [add_mul,mul_assoc (2:ℝ)]
  refine ⟨_,hde.add cv,?_⟩
  intro x t tp st tu
  have d:=clamp_distance (y:=affineCDF P A b x t)
    (show leftFit ν x t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)
  by_cases v:x∈E
  · exact d.trans ((min_le_left ..).trans ((ex x v).trans (le_add_of_nonneg_left (ch.nn x))))
  obtain ⟨j,k,l⟩:=pass_bounds kp (logSize_ge_one n p) tu
  exact d.trans ((min_le_right ..).trans ((h x v t tp st j k l).2.trans (add_le_add le_rfl (dom _))))

end OrdinaryWildThreeHalves.EvenFit.One
