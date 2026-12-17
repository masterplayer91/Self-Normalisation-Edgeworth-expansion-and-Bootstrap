import ActualEmpiricalLevel
import RescaleLiftGap
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalFrequency EmpiricalTube EmpiricalMoments EmpiricalTwoBands TrueBoundedComponent EmpiricalCube OrdinaryCLT EmpiricalOrdinary EmpiricalRankEvents EmpiricalEndpoint

theorem rowFourth_integral {p n:ℕ}[NeZero p][NeZero n](P:RowLaw p){M:ℝ}(mom:momentBound P 4 M):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    Integrable (rowFourth (n:=n) (p:=p)) μ ∧ (∫x,rowFourth x ∂μ)≤256*p*M:=by
  intro μ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  obtain ⟨ii,ib⟩:=norm_moment P (by norm_num:0≤(4:ℝ)) mom
  simp only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast] at ii ib
  have f:Measurable (fun u:Vec p=>‖u‖^4):=by fun_prop
  have ct(i:Fin n):Integrable (fun z:Rows n p=>‖z i‖^4) μ:=
    ((projection_preserves (P:Measure (Vec p)) i).integrable_comp f.aestronglyMeasurable).2 ii
  have ie(i:Fin n):(∫z:Rows n p,‖z i‖^4 ∂μ)=(∫u:Vec p,‖u‖^4 ∂(P:Measure (Vec p))):=by
    have q:=(integral_map (μ:=μ) (measurable_pi_apply i).aemeasurable (f.aestronglyMeasurable (μ:=μ.map (fun x=>x i))))
    rw [(projection_preserves (P:Measure (Vec p)) i).map_eq] at q
    exact q.symm
  refine ⟨((integrable_finset_sum _ (fun i _=>ct i)).const_mul _).const_mul _,?_⟩
  unfold rowFourth
  rw [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _=>ct i)]
  simp only [ie,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ np.ne',one_mul]
  nlinarith only [ib]

/-- The same standardized, centered resampling law in the actual calibration
cdf. Both transitions use the lower quantile at its original level. -/
theorem outer_coverage_exact {p n:ℕ}[NeZero p][NeZero n](x:Rows n p)(d:Vec p)(pd:∀j,0<d j)
    {a:ℝ}(a0:0<a)(a1:a≤1):
    outerCoverage empirical .upper x a = coverage (standardizedFitted x d) (empiricalSingle (n:=n) .upper) a:=by
  let P:RowLaw p:=⟨fitted x,fitted_prob x⟩
  have eq:scaleLaw d P=standardizedFitted x d:=by
    apply Subtype.ext
    change ((indexLaw n).map (centered x)).map (units d)=(indexLaw n).map _
    rw [Measure.map_map (units_measurable d) (measurable_of_finite _)]
    rfl
  have transfer:=pivotLaw_reunit (n:=n) .directUpper (0:ℝ) d (fun j=>(pd j).ne') (fun _=>pd) P
  have rank(P:RowLaw p):coverage P (empiricalSingle (n:=n) .upper) a=
       (pivotLaw .directUpper 0 n P).real (Iio a):=by
    unfold coverage pivotLaw
    have ev:{z:Rows n p|empiricalSingle .upper z a}=(pivot (n:=n) .directUpper 0) ⁻¹' Iio a:=by
      ext z;exact EmpiricalCalibration.empirical_direct_order .upper z a0 a1
    rw [ev,Measure.real,Measure.map_apply (pivot_measurable ..) measurableSet_Iio]
  rw [←eq,rank,transfer,←rank]
  change empirical x {y|empiricalSingle .upper y a}=(Measure.pi fun _:Fin n=>fitted x).real _
  exact fitted_exact x _ (ordinary_measurable .upper a0 a1)

/-- Two levels of the actual finite empirical law. Uniform constants in the
inner bound are chosen before either observed parent and its fourth moment. -/
theorem two_empirical_levels {p k d:ℕ}[NeZero p](F:Frame p k d){κ Λ b ρ A:ℝ}
    (kp:0<κ)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ap:0<A):
    ∃G c v c' v' L D₁ D₂:ℝ,0<G ∧ 0<c ∧ 0≤v ∧ v<1 ∧ 0<c' ∧ 0≤v' ∧ v'<1 ∧ 0<L ∧ 0<D₁ ∧ 0<D₂ ∧
    ∀{M:ℝ},0≤M→∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 4 M→spectralBounds P κ Λ→
    localBand F P b (G*maxFreq n p) ρ→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D₁*(1+p*M)/n ∧
    ∀x:Rows n p,x∉Z→LevelFit F x (κ/2) (Λ+κ/2) c (L*maxFreq n p) v ∧
      let Q:=standardizedFitted x (varianceScale x)
      ∃S:Set (Rows n p),(Measure.pi (fun _:Fin n=>(Q:Measure (Vec p)))).real S≤D₂*(1+p*rowFourth x)/n ∧
        ∀y:Rows n p,y∉S→LevelFit F y (κ/2/2) ((Λ+κ/2)+κ/2/2) c' (A*maxFreq n p) v':=by
  obtain ⟨c,u,cp,up,ul,outer⟩:=one_empirical_level (Λ:=Λ) F kp bp r0 r1
  obtain ⟨t,v,tp,vp,vl,inner⟩:=one_empirical_level (Λ:=Λ+κ/2) F (half_pos kp) cp up ul
  obtain ⟨L,D₂,lp,d2,inn⟩:=inner A ap
  obtain ⟨G,D₁,gp,d1,out⟩:=outer L lp
  refine ⟨G,c,u,t,v,L,D₁,D₂,gp,cp,up,ul,tp,vp,vl,lp,d1,d2,?_⟩
  intro M mp n _ P std mom spec gap
  obtain ⟨Z,zz,outer⟩:=out mp n P std mom spec gap
  refine ⟨Z,zz,?_⟩
  intro x hx
  have z:=outer x hx
  exact ⟨z,inn (show 0≤rowFourth x by unfold rowFourth;positivity) n _ z.standard z.moment z.spectral z.window⟩
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.two_empirical_levels
#print axioms SelfNormalized.EmpiricalReservoir.rowFourth_integral
#print axioms SelfNormalized.EmpiricalReservoir.outer_coverage_exact
