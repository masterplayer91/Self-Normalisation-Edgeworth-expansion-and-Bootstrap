import NativeCubeWidthTransfer
open MeasureTheory Set Real Filter
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OrdinaryCLT EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalReservoir CubeDensityChart EmpiricalCube BootstrapInterpolation
open PolynomialBandShift (Frame)

/-- Smooth, physically observed population cube primitive for the two
calibrations. Only the single unperturbed smooth radius needs a probability
expansion. The two neighboring radii require pointwise width agreement on
one ordinary sample, not a probability expansion. -/
def ChartedPhysical {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p)(D κ K b ρ η W:ℝ)(flag:Bool):Prop:=
  ∃w:EV k×(ℝ×ℝ)→Vec p,∃R U A C:ℝ,ContDiff ℝ 2 w ∧ (∀v,R<‖v‖→∀j,w v j=1) ∧ 0≤U ∧ 0<A ∧ 0<C ∧
    ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),NativeClass F D κ K b ρ A n M P→∀a∈Icc η (1-η),
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)));let h:=(sqrt (n:ℝ))⁻¹
    let z:=a+(if flag then 0 else B P a/(n:ℝ))
    ∃t:ℝ×ℝ,∃Z:Set (Rows n p),μ.real Z≤C*ratePrice n M ∧ |μ.real {x|smoothCube F w h t x}-z|≤C*ratePrice n M ∧
      ∀x∉Z,∀s∈({-W,W}:Finset ℝ),chartWidthAgreement F w h t U (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B flag) a s) x

theorem physical_from_single_smooth_cube {p k:ℕ}[NeZero p][NeZero k](F:Frame p k 4)(B:RankSymbol p){D κ K b ρ η W:ℝ}
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(flag:Bool)(model:ChartedPhysical F B D κ K b ρ η W flag):
    PhysicalPrimitive F B D κ K b ρ η W flag:=by
  obtain ⟨w,R,U,A,C,wd,cut,up,ap,cp,est⟩:=model
  obtain ⟨J,jp,tube⟩:=native_cube_width_transfer F bp r0 r1 up w wd cut
  let H:=2*C+J*(1+(p:ℝ))
  refine ⟨max 1 A,H,zero_lt_one.trans_le (le_max_left ..),by dsimp only [H];positivity,?_⟩
  filter_upwards [est,tube,eventually_ge_atTop (1:ℕ)] with n use shell nn
  intro _ P M parent a ac μ z
  obtain ⟨t,Z,cost,mid,agree⟩:=use P M (parent.weaken (le_max_right ..)) a ac
  have n1:1≤(n:ℝ):=by exact_mod_cast nn
  have w9:localBand F P b ((n:ℝ)^9) ρ:=by
    intro f hf;apply parent.window _ ⟨hf.1,hf.2.trans ?_⟩
    apply le_trans _ (le_mul_of_one_le_left (by unfold maxFreq;positivity) (le_max_left 1 A))
    unfold maxFreq;rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num; linarith only [Nat.cast_nonneg (α:=ℝ) p])
  let h:=(sqrt (n:ℝ))⁻¹
  let physical:=fun s=>physicalRankEvent (n:=n) (seenSymbol (p:=p) sectionTwoSymbol) (phaseSymbol B flag) a s
  have m0:0≤M:=parent.nonnegative
  have conv: 1+(p:ℝ)*M≤(1+p)*(1+M):=by nlinarith only [Nat.cast_nonneg (α:=ℝ) p,m0]
  have jcost:J*(1+(p:ℝ)*M)/(n:ℝ)^2≤J*(1+p)*ratePrice n M:=by
    unfold ratePrice;rw [←mul_div_assoc, mul_assoc J];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left conv jp.le) (sq_nonneg _)
  have out(s:ℝ)(ss:s∈({-W,W}:Finset ℝ)):|μ.real (physical s)-z|≤H*ratePrice n M:=by
    have move:=shell P m0 parent.unit parent.moment w9 t (physical s) Z (fun x hx=>agree x hx s ss)
    have bd:=move.trans (add_le_add cost jcost)
    let orig:=μ.real {x|smoothCube F w h t x}
    change |μ.real (physical s)-orig|≤_ at bd
    change |orig-z|≤_ at mid
    have add:μ.real (physical s)-z=(μ.real (physical s)-orig)+(orig-z):=by ring
    rw [add];apply (abs_add_le ..).trans ((add_le_add bd mid).trans_eq _);dsimp only [H];ring
  exact ⟨(by rw [←neg_sub];exact (neg_le_abs _).trans (out (-W) (by simp))),
    (le_abs_self _).trans (out W (by simp))⟩

/-- End-to-end reduction with no rank or calibrated coverage input. The
remaining analytic estimates are a signed population raw cube, and a signed
population physical width chart. The same-sample random-price crossings and
the two real discrete bootstrap CDFs are handled here. -/
theorem prepivot_rate_from_two_signed_cubes (p:ℕ)[NeZero p](B:RankSymbol p){η M κ K b ρ:ℝ}
    (ep:0<η)(eh:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1)
    (raw:∀k:ℕ,∀F:Frame p k 4,∀D i I c u e:ℝ,0<D → 0 < i → 0 < I → 0<c → 0≤u → u<1 → 0<e → e≤1/2 → RawPrimitive F B D i I c u e)
    (physical:∀k:ℕ,∀F:Frame p k 4,∀D i I c u e W:ℝ,0<D → 0 < i → 0 < I → 0<c → 0≤u → u<1 → 0<e → e≤1/2 → 0<W → ∀flag,ChartedPhysical F B D i I c u e W flag):
    FixedEmpiricalRate p (fun _ _=>prepivot) 6 2 η M κ K b ρ 4:=by
  apply prepivot_rate_from_native_primitives p B ep eh mp kp Kp bp r1 raw
  intro k F D i I c u e W dp ip Ip cp up ul e0 eu wp flag
  haveI:NeZero k:=⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (packedLin F (Classical.arbitrary (Fin p))).isLt)⟩
  exact physical_from_single_smooth_cube F B cp up ul flag (physical k F D i I c u e W dp ip Ip cp up ul e0 eu wp flag)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.prepivot_rate_from_two_signed_cubes
