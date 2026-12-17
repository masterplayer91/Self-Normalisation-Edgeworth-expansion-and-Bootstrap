import FittedFiniteCenter
import CommonNativeCenter
import NativeZeroPrice
open MeasureTheory Real Set Filter Finset
open scoped BigOperators ContDiff Classical Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments EmpiricalReservoir EmpiricalOrdinary EmpiricalCube EmpiricalGaussian
open EmpiricalPrice (spectralClass)
open PolynomialBandShift (Frame)
set_option maxRecDepth 2400
set_option maxHeartbeats 1200000

/-- The actual fitted four-term reference expression achieves the required
coverage center for both calibrations. All fitted quantities use the same
sample, empirical parents have the same constant, and the spectral/level
constants precede the sixth-moment budget. -/
theorem verified_fitted_rate {p k:ℕ}[NeZero p](F:Frame p k 4){D η:ℝ}(dp:0<D)(s:RankGeometry)(ep:0<η)(flag:Bool):
    RetainedPhysical F D s η flag:=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    haveI:NeZero k:=⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (packedLin F (0:Fin (p+1))).isLt)⟩
    obtain ⟨χ⟩:=analytic_width_exists F s ep flag
    let K:=nuisanceClass (p+1) s.lower s.upper η
    have kc:IsCompact K:=nuisance_class_compact s.lower_pos s.upper_pos ep
    have data(e:Nuisance (p+1))(he:e∈K):=nuisance_class_data s.lower_pos s.upper_pos ep he
    have inc(e)(he:e∈K):(packedScatter F e.1,(0:ℝ),e.2.2)∈χ.O:=
      χ.packed_in_O (spectral_packed_anchor F s ep (z:=(e.1,e.2.2)) (data e he).1)
    let c:Family0 (p+1):=fun v=>(χ.f v).1
    let k4:Family4 (p+1):=fun v=>(χ.f v).2.1
    let g:Family33 (p+1):=fun v=>(χ.f v).2.2
    have sm:=χ.coefficient_smooth
    obtain ⟨C,cp,physical⟩:=native_retained_center F K kc χ.O χ.open_O inc χ.q c k4 g χ.width.w (χ.width.smooth.of_le (by decide))
      χ.width.positive χ.width.outer χ.C χ.H χ.cap χ.bounded χ.physical
      (fun e he=>(data e he).2.1) (fun e he=>(data e he).2.2.1) (fun e _=>(χ.radius _).1) (fun e _=>(χ.radius _).2)
      χ.smooth_q sm.1 sm.2.1 sm.2.2 s.lower_pos s.upper_pos dp.le
    obtain ⟨J,jp,bias⟩:=fitted_finite_center p F ep s flag χ
    refine ⟨χ.width,1,C+J,zero_lt_one,add_pos cp jp,?_⟩
    filter_upwards [physical,bias] with n applyPrice applyBias
    intro _ P M base a ac
    obtain ⟨_,inK,fac,_,iv,_,_⟩:=canonical_nuisance P s.lower_pos s.upper_pos ep ac base.unit base.spectrum
    let A:=canonicalFactor P;let R:Entries (p+1):=correl P;let H:=Matrix.of (invEntries R)
    have gn:((A*A.transpose:Entries (p+1)),(H:Entries (p+1)),a)∈K:=by rw [fac];exact inK
    have r:=applyPrice P base.nonnegative base.unit base.moment base.spectrum base.support A H a fac gn iv
    have v:retainedValue (n:=n) F P χ.width.w χ.width.smooth.continuous.measurable a=(∑j∈range 4,weightedRow (n:=n) F P A χ.width.w χ.width.smooth.continuous.measurable a j):=rfl
    have value:|retainedValue (n:=n) F P χ.width.w χ.width.smooth.continuous.measurable a-correctedCenter F χ P a n|≤C*ratePrice n M:=by
      rw [v];unfold correctedCenter parentCenter;rw [rank_step_eq,rank_pair_eq]
      rw [fac] at r
      exact r
    have corr:=applyBias P base.nonnegative base.unit base.moment base.spectrum a ac
    let t:=a+(if flag then 0 else canonicalBias (p+1) P a/(n:ℝ))
    let m:=correctedCenter F χ P a n
    let v':=retainedValue (n:=n) F P χ.width.w χ.width.smooth.continuous.measurable a
    change |v'-t|≤_
    rw [show v'-t=(v'-m)+(m-t) by ring]
    apply (abs_add_le ..).trans ((add_le_add value corr).trans_eq _);ring
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.verified_fitted_rate
