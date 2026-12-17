import CommonNativeCenter
import FrozenNuisanceClass
import RawFrozenRate
open MeasureTheory Real Set Filter Finset
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments GaussianReference BootstrapInterpolation EmpiricalReservoir EmpiricalGaussian EmpiricalCube EmpiricalOrdinary
open PolynomialBandShift (Frame)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200

/-- The Gaussian-quantile cube for the actual self-normalized sample, evaluated
at every central level. Constants, including the threshold sample size, are
uniform over the native covariance and finite-frequency classes. -/
theorem fixed_raw_cube_endpoint {p k:ℕ}[NeZero p](F:Frame p k 4){D η:ℝ}(dp:0<D)(s:RankGeometry)
    (ep:0<η):FixedRawCube F D s η:=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    haveI:NeZero k:=⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (packedLin F (Classical.arbitrary (Fin (p+1)))).isLt)⟩
    let e:=η/2
    have hp:0<e:=half_pos ep
    let N:=frozenNuisanceClass (p+1) s.lower s.upper e
    have hN:IsCompact N:=frozen_nuisance_compact s.lower_pos s.upper_pos hp
    have data:=fun (u:Nuisance (p+1))(hu:u∈N)=>frozen_nuisance_data s.lower_pos s.upper_pos hp hu
    obtain ⟨w,O,J,R,C,Cp,op,inc,agree,wd,wb,cut,hC⟩:=frozen_native_expansion F dp s.lower_pos s.upper_pos s.cutoff_pos s.gap_nonnegative s.gap_lt hp
    let rad:=1+max (2*J) (sqrt ((p+1:ℕ)/e))
    have rad₁:2*J≤rad:=(le_max_left ..).trans (le_add_of_nonneg_left zero_le_one)
    have rad₂:∀u∈N,u.2.2<rad:=by
      intro u hu
      apply ((data u hu).2.2.2.2.trans (le_max_right (2*J) _)).trans_lt
      exact lt_add_of_pos_left _ zero_lt_one
    have wd':ContDiff ℝ 11 w:=wd.of_le (by decide)
    obtain ⟨B,Bp,hB⟩:=native_retained_center F N hN O op (fun u hu=>inc _ (data u hu).1)
      Prod.snd 0 0 0 w wd' (fun x j=>(wb x j).1.le) cut rad J rad₁ (fun x j=>(wb x j).2) agree
      (fun u hu=>(data u hu).2.1) (fun u hu=>(data u hu).2.2.1) (fun u hu=>(data u hu).2.2.2.1)
      rad₂ contDiff_snd contDiff_const (fun _=>contDiff_const) (fun _ _=>contDiff_const)
      s.lower_pos s.upper_pos dp.le
    obtain ⟨L,Lp,analytic⟩:=uniform_frozen_center (p:=p+1) s.lower_pos s.upper_pos hp
    refine ⟨1,C+B+L,zero_lt_one,by positivity,?_⟩
    filter_upwards [hC,hB,eventually_ge_atTop (4:ℕ)] with n rect center hn
    intro _ P M cls a ac
    let A:=canonicalFactor P
    let H:=Matrix.of (invEntries (correl P))
    let t:=factorRadius A a
    obtain ⟨_,_,fac,dg,inv,_,_⟩:=canonical_nuisance P s.lower_pos s.upper_pos hp ac cls.unit cls.spectrum
    have hm:(correl P,(H:Entries (p+1)),t)∈N:=frozen_canonical_nuisance P s.lower_pos s.upper_pos hp cls.unit cls.spectrum ac
    have mem:((A*A.transpose:Entries (p+1)),(H:Entries (p+1)),t)∈N:=by rw [show A*A.transpose=correl P from fac];exact hm
    have n1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
    have w9:localBand F P s.cutoff ((n:ℝ)^9) s.gap:=by
      intro f hf;apply cls.window _ ⟨hf.1,hf.2.trans ?_⟩
      rw [one_mul];unfold maxFreq;rw [←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le n1
      exact (show (9:ℝ)≤11 by norm_num).trans (le_add_of_nonneg_right (by positivity))
    let z:=(n:ℝ)⁻¹
    let τ:=(n.choose 2:ℝ)/(n:ℝ)^3
    let h:=(sqrt (n:ℝ))⁻¹
    let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,t))
    have mu:MeasurableSet U:=positive_cube_measurable _ _ (packed_faces_meas _) (width_meas F wd.continuous.measurable h (h,t))
    let T:=∑j∈range 4,weightedRow (n:=n) F P A w wd.continuous.measurable t j
    have r:|rectangleMass P n (cube t)-T|≤C*ratePrice n M:=by
      simpa only [ratePrice,mul_div_assoc] using rect P cls.nonnegative cls.unit cls.moment cls.spectrum w9 cls.support A fac a ac mu
    have b:=center P cls.nonnegative cls.unit cls.moment cls.spectrum cls.support A H t fac mem inv
    change |T-finiteRankCenter (fun j=>leadingReference j rad Prod.snd 0 0 0 ((A*A.transpose,H,t):Nuisance (p+1)))
      (rankCoupling P) Prod.fst (fun u=>A.mulVec u.2) (A*A.transpose) z τ|≤_ at b
    rw [show A*A.transpose=correl P from fac] at b
    change |T-frozenCenter P A H t rad z τ|≤_ at b
    have l:=analytic P cls.nonnegative cls.unit cls.spectrum cls.moment a ac rad n hn (rad₂ _ hm)
    let V:=frozenCenter P A H t rad z τ
    let Y:=a+sectionTwoSymbol P a/(n:ℝ)
    change |V-Y|≤_ at l
    change |rectangleMass P n (cube t)-Y|≤_
    exact (abs_sub_le _ T _).trans ((add_le_add r ((abs_sub_le _ V _).trans (add_le_add b l))).trans_eq (by ring))
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.fixed_raw_cube_endpoint
