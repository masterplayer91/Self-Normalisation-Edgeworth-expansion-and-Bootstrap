import SelfNormalized.Section840ChooseSelect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open EvenFit EvenFit.One EvenFit.Signed
open Response (Calibrated stretch)

/-- Choose a common height, score variance, central window and geometric
price for the calibrated tangent intersections. These constants are uniform
in the multiplier law, sample size, dimension and selected level. -/
theorem select_central {M κ K B η u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K)
    (ep:0<η) (eu:η<1/2) (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1) (c:ℝ) (cp:0<c) :
    ∃ H L q z r δ:ℝ,0≤H ∧ 0≤L ∧ 1≤q ∧ 0≤z ∧ 0<r ∧ 0<δ ∧
    ∀ (ν:ProbabilityMeasure ℝ),boundedWeights ν B →
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ), hdRate n p<δ →
    ∀s f, Calibrated n P F M κ K η c a s f →
    let l:=stretch κ K η c^2*logSize 1 p
    ∀ (lp:0<l) (sz:mass (linearArray n P F s f⁻¹)≤√l),
    let W:=fittedWeights n P F s f⁻¹ l lp sz
    let g:=responseScale n P F s l*l/f
    let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
    |s|≤q*√(logSize n p) ∧ |g|≤H*√(logSize n p) ∧
    HasScore (P:Measure (Vec p)) Y L ∧ Motion.Score P (Strip.scaled n g Y) (H^2*L) ∧
    ∀ J:Finset (Fin p), J.Nonempty → J.card≤lastIndex (rate n p) →
    ∃ g:OneBudget n p J.card (order n) s (Signed.height n p r) r (H^2*L) M κ K u ρ,
      g.value≤5*z^J.card := by
  let H:=Response.largeCost κ K η c*stretch κ K η c
  let L:=Calibration.energy M (B^4)
  have rt:=zero_lt_one.trans_le (Response.radius_one (η:=η) (U:=K) kn cp.le)
  have sn:=Response.norm_positive kn K η
  have hn : 0≤H := by unfold H Response.largeCost Response.slopeCost; positivity
  have ln : 0≤L := by unfold L Calibration.energy; positivity
  have qo:=Response.fac_one η
  obtain ⟨r,z,ε,rp,_,zn,εp,fit⟩ := select_one mn kn kp (mul_nonneg (sq_nonneg H) ln) gu gr ru qo
  refine ⟨H,L,Response.factor η,z,r,ε^2,hn,ln,qo,zn,rp,sq_pos_of_pos εp,?_⟩
  intro ν wt n p _ _ P F a small s f w l lp sz W g Y
  have sr : rate n p ≤ ε := le_of_sq_le_sq (by rw [rate_squared];exact small.le) εp.le
  have sh : |s|≤Response.factor η*√(logSize n p) :=
    w.cen.sq.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Response.log_mono n p))
      (zero_le_one.trans qo))
  obtain ⟨fp,_,_,_,_,_,_,_,_,_,_,gb⟩:=w.normalizations
  have sp:=responseScale_pos n P F s l
  have gn:0≤g:=by unfold g;positivity
  have gh:g≤H*√(logSize n p):=by
    refine le_trans gb ?_
    unfold H
    rw [sqrt_mul (sq_nonneg _),sqrt_sq rt.le,mul_assoc]
  have sc:HasScore (P:Measure (Vec p)) Y (Calibration.energy M (fourth ν)):=
    Strip.actual_score w.cen.law mn W (fourth ν) _
  have hs:HasScore (P:Measure (Vec p)) Y L:=
    ⟨sc.meas,sc.int,sc.zero,sc.second,sc.est.trans (Response.actual_energy_price mn wt)⟩
  refine ⟨sh,by rw [abs_of_nonneg gn];exact gh,hs,Strip.scaled_score hs ln gn gh,?_⟩
  intro J hj bd
  exact fit n p sr s sh J (Finset.card_pos.mpr hj) (bd.trans (Nat.sub_le _ 1))

#print axioms select_central
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
