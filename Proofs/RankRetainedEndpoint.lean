import CanonicalFittedWidth
import UniversalRankPrimitive
import NativePhysicalExpansion
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Classical Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart EmpiricalCube EmpiricalOrdinary EmpiricalReservoir BootstrapInterpolation GaussianReference
open EmpiricalPrice (spectralClass)
open PolynomialBandShift (Frame)

/-- A smooth compact continuation of the explicit physical critical width.
The signs in its probability-level correction are fixed in nativeWidth. -/
structure TrueWidth {p k}(F:Frame p k 4)(s:RankGeometry)(η:ℝ)(flag:Bool) where
  w : EV k×(ℝ×ℝ)→Vec p
  O : Set (EV k×(ℝ×ℝ))
  R : ℝ
  smooth : ContDiff ℝ 20 w
  positive : ∀x j,0≤w x j
  outer : ∀v,R<‖v‖→∀j,w v j=1
  domain_open : IsOpen O
  domain_contains : packedCoefficientClass F (spectralClass p s.lower s.upper η 1) (1+sqrt k)⊆O
  agrees : EqOn w (nativeWidth F flag) O

theorem true_width_exists {p k:ℕ}[NeZero p](F:Frame p k 4)(s:RankGeometry){η:ℝ}(ep:0<η)(flag:Bool):Nonempty (TrueWidth F s η flag):=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    obtain ⟨w,O,c,C,R,op,inc,agree,cp,smooth,pb,cut⟩:=true_width_extension p F 19 s.lower_pos s.upper_pos ep flag
    exact ⟨⟨w,O,R,smooth,fun x j=>cp.le.trans (pb x j).1,cut,op,inc,agree⟩⟩

def retainedValue {p k n:ℕ}(F:Frame p k 4)(P:RowLaw p)(w:EV k×(ℝ×ℝ)→Vec p)(wm:Measurable w)(a:ℝ):ℝ:=
  let h:=(sqrt (n:ℝ))⁻¹
  let μ:=packedLaw F P h
  let G:=projectedNormal F h (canonicalFactor P) (referenceScatter F P h)
  let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,a))
  let closed:=indicatorTest U (positive_cube_measurable _ _ (packed_faces_meas F) (width_meas F wm h (h,a)))
  ∑j∈range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect μ G)^[j] closed)).value 0

/-- Only a finite signed *reference* expression is left here. Neither an
actual coverage probability nor an actual rank or bootstrap distribution
appears on the left side of this estimate. -/
def RetainedPhysical {p k:ℕ}(F:Frame p k 4)(D:ℝ)(s:RankGeometry)(η:ℝ)(flag:Bool):Prop:=
  ∃χ:TrueWidth F s η flag,∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),
    NativeClass F D s.lower s.upper s.cutoff s.gap A n M P→∀a∈Icc η (1-η),
      |retainedValue (n:=n) F P χ.w χ.smooth.continuous.measurable a-
        (a+(if flag then 0 else canonicalBias p P a/(n:ℝ)))|≤C*ratePrice n M

def FixedRawCube {p k:ℕ}(F:Frame p k 4)(D:ℝ)(s:RankGeometry)(η:ℝ):Prop:=
  ∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),
    NativeClass F D s.lower s.upper s.cutoff s.gap A n M P→∀a∈Icc (η/2) (1-η/2),
      |rectangleMass P n (cube (factorRadius (canonicalFactor P) a))-(a+sectionTwoSymbol P a/(n:ℝ))|≤C*ratePrice n M

theorem physical_from_retained {p k:ℕ}[NeZero p](F:Frame p k 4){D η:ℝ}(dp:0<D)(s:RankGeometry)
    (flag:Bool)(refBound:RetainedPhysical F D s η flag):PhysicalAt F D s η (canonicalBias p) flag:=by
  haveI:NeZero k:=⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (packedLin F (Classical.arbitrary (Fin p))).isLt)⟩
  obtain ⟨χ,A,C,ap,cp,val⟩:=refBound
  refine ⟨levelFamily0 p flag,levelFamily4 p flag,levelFamily33 p flag,χ.w,χ.O,χ.R,level_family_identity flag,
    χ.smooth.of_le (by decide),χ.outer,χ.domain_open,χ.domain_contains,χ.agrees,?_⟩
  obtain ⟨H,hp,replace⟩:=native_physical_expansion F s.lower_pos s.upper_pos s.cutoff_pos s.gap_nonnegative s.gap_lt dp.le
    χ.w (χ.smooth.of_le (by decide)) χ.positive χ.outer
  refine ⟨max 1 A,C+H,zero_lt_one.trans_le (le_max_left ..),add_pos cp hp,?_⟩
  filter_upwards [val,replace,eventually_ge_atTop (1:ℕ)] with n eq mse one
  intro _ P M base a ac h z
  have n1:1≤(n:ℝ):=by exact_mod_cast one
  have w9:EmpiricalReservoir.localBand F P s.cutoff ((n:ℝ)^9) s.gap:=by
    intro f hf;apply base.window _ ⟨hf.1,hf.2.trans ?_⟩
    apply le_trans _ (le_mul_of_one_le_left (by unfold EmpiricalCube.maxFreq;positivity) (le_max_left 1 A))
    unfold EmpiricalCube.maxFreq;rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num;linarith only [Nat.cast_nonneg (α:=ℝ) p])
  have sy:(Matrix.of (correl P)).transpose=Matrix.of (correl P):=by ext i j;dsimp [correl];simp_rw [mul_comm]
  have fac:canonicalFactor P*(canonicalFactor P).transpose=correl P:=
    EmpiricalPrice.gram_factorOf _ (EmpiricalPrice.ps_of_spectrum _ sy s.lower_pos.le (OrdinaryCLT.scatter_cov_spectrum P base.spectrum))
  have mass:=mse P base.nonnegative base.unit base.moment base.spectrum w9 base.support (canonicalFactor P) fac (h,a)
    (positive_cube_measurable _ _ (packed_faces_meas F) (width_meas F χ.smooth.continuous.measurable h (h,a))) 0
  simp only [zero_add] at mass
  let χsum:=retainedValue (n:=n) F P χ.w χ.smooth.continuous.measurable a
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  let q:=μ.real {x|smoothCube F χ.w h (h,a) x}
  change |q-χsum|≤H*(1+M)/(n:ℝ)^2 at mass
  have reference:|χsum-z|≤C*ratePrice n M:=eq P M (base.weaken (le_max_right ..)) a ac
  change |q-z|≤_
  rw [show q-z=(q-χsum)+(χsum-z) by ring]
  apply (abs_add_le ..).trans ((add_le_add mass reference).trans_eq _);unfold ratePrice;ring

/-- No Gaussian/empirical law equivalence, covariance fit, finite quantile,
same-sample width, shell, random price, operator error or symbol size bound
is assumed. It remains to evaluate exactly two explicit finite signed
reference sums and the unstudentized-Gaussian-centered raw-cube remainder. -/
theorem prepivot_rate_from_retained_values {p:ℕ}[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(eu:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1)
    (raw:∀k:ℕ,∀F:Frame p k 4,∀D:ℝ,0<D→∀s:RankGeometry,∀e:ℝ,0<e→e≤1/2→FixedRawCube F D s e)
    (retained:∀k:ℕ,∀F:Frame p k 4,∀D:ℝ,0<D→∀s:RankGeometry,∀e:ℝ,0<e→e≤1/2→∀flag:Bool,RetainedPhysical F D s e flag):
    FixedEmpiricalRate p (fun _ _=>prepivot) 6 2 η M κ K b ρ 4:=by
  apply prepivot_rate_from_three_classes ep eu mp kp Kp bp r1
  intro k F D dp s t u _ _
  have d1:0<2*(D+1):=by positivity
  have d2:0<2*(2*(D+1)+1):=by positivity
  have e2:η/2≤1/2:=by linarith only [ep,eu]
  exact ⟨canonicalBias p,raw_primitive_of_rectangle_rate F t.lower_pos t.upper_pos ep (raw k F _ d1 t η ep eu),
    raw_primitive_of_rectangle_rate F u.lower_pos u.upper_pos (half_pos ep) (raw k F _ d2 u _ (half_pos ep) e2),
    physical_from_retained F dp s true (retained k F _ dp s _ ep eu true),
    physical_from_retained F d1 t false (retained k F _ d1 t _ (half_pos ep) e2 false)⟩
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.prepivot_rate_from_retained_values
