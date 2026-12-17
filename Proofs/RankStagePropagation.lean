import OneSidedProgram
open MeasureTheory Set Real Filter
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalEndpoint
open PolynomialBandShift (Frame)

def programCut {p n:ℕ}[NeZero p][NeZero n](flag:Bool)(η:ℝ)(x:Rows n p)(a:ℝ):ℝ:=
  cutoff empirical .upper x (if flag then calibratedLevel empirical .upper x η a else a)

def sampleProgram {p q:ℕ}[NeZero p](F:Frame p q 3)(κ K η b ρ:ℝ)(flag:Bool):Prop:=
  ∃A C δ:ℝ,0<A ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](x:Rows n p),
    LevelFit F x κ K b (A*EmpiricalCube.maxFreq n p) ρ→parentPrice p n (rowFourth x)≤δ→
    ∀a∈Icc η (1-η),|programCut flag η x a-fittedCenter (n:=n) flag (cubeParent x) a|≤C*parentPrice p n (rowFourth x)

def parentProgram {p q:ℕ}[NeZero p](F:Frame p q 3)(κ K η b ρ D:ℝ)(flag:Bool):Prop:=
  ∃A C δ:ℝ,0<A ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n]{M:ℝ}(P:RowLaw p),0≤M→
    standardRows P→momentBound P 4 M→spectralBounds P κ K→
    localBand F P b (A*EmpiricalCube.maxFreq n p) ρ→(∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→
    parentPrice p n M≤δ→∀a∈Icc η (1-η),
    |cutoffCoverage (n:=n) P (fun x=>programCut flag η x a)-levelCenter (n:=n) flag P a|≤C*parentPrice p n M

theorem local_band_cut {p k d:ℕ}{F:Frame p k d}{P:RowLaw p}{b R T ρ:ℝ}(le:R≤T)(hw:localBand F P b T ρ):
    localBand F P b R ρ:=fun t ht=>hw t ⟨ht.1,ht.2.trans le⟩

theorem level_band_cut {p k d n:ℕ}[NeZero n]{F:Frame p k d}{x:Rows n p}{κ K b R T ρ:ℝ}
    (rt:R≤T)(hw:LevelFit F x κ K b T ρ):LevelFit F x κ K b R ρ:=
  { hw with window:=local_band_cut rt hw.window }

theorem price_nonneg {p n:ℕ}{M:ℝ}(mn:0≤M):0≤parentPrice p n M:=by dsimp only [parentPrice];positivity

theorem fourth_price_guard {p n:ℕ}[NeZero p][NeZero n](P:RowLaw p){M δ:ℝ}(mn:0≤M)(mom:momentBound P 4 M)(dp:0<δ):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    μ.real {x:Rows n p|δ≤parentPrice p n (rowFourth x)}≤((1+256*p)/δ)*parentPrice p n M:=by
  intro μ
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  obtain ⟨ii,ib⟩:=rowFourth_integral (n:=n) P mom
  have wi:Integrable (fun x:Rows n p=>parentPrice p n (rowFourth x)) μ:=
    ((integrable_const 1).add (ii.const_mul (p:ℝ))).div_const _
  have pw(x:Rows n p):0≤parentPrice p n (rowFourth x):=price_nonneg (by unfold rowFourth;positivity)
  have mk:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all μ pw) wi δ
  have ea:(∫x:Rows n p,parentPrice p n (rowFourth x) ∂μ)≤(1+256*p)*parentPrice p n M:=by
    dsimp only [parentPrice]
    rw [integral_div,integral_add (integrable_const _) (ii.const_mul _),integral_const,integral_const_mul,←mul_div_assoc]
    simp only [measureReal_univ_eq_one,one_smul]
    apply div_le_div_of_nonneg_right _ np.le
    nlinarith only [mul_le_mul_of_nonneg_left ib (Nat.cast_nonneg p:0≤(p:ℝ)),Nat.cast_nonneg (α:=ℝ) p,
      mul_nonneg (Nat.cast_nonneg p:0≤(p:ℝ)) mn]
  exact ((le_div_iff₀ dp).2 (by simpa only [mul_comm δ] using mk.trans ea)).trans_eq (by ring)

/-- Apply a genuine fitted-row expansion at the next empirical generation,
and pay for a large fitted fourth moment using the original fourth moment.
This principle is used once at each level of calibration. -/
theorem propagate_stage {p q:ℕ}[NeZero p](F:Frame p q 3){κ K η b ρ D:ℝ}(kp:0<κ)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)
    (flag:Bool)
    (fit:∀c u:ℝ,0<c→0≤u→u<1→sampleProgram F (κ/2) (K+κ/2) η c u flag)
    (kernel:∀J:ℝ,0≤J→fittedProgramKernel F κ K η b ρ D J flag):
    parentProgram F κ K η b ρ D flag:=by
  obtain ⟨c,u,cp,u0,u1,first⟩:=one_empirical_level (Λ:=K) F kp bp r0 r1
  obtain ⟨A,C,τ,Ap,Cp,τp,st⟩:=fit c u cp u0 u1
  obtain ⟨G,E,Gp,Ep,level⟩:=first A Ap
  let J:=C+E+(1+256*p)/τ
  have jp:0≤J:=by dsimp [J];positivity
  obtain ⟨L,V,δ,Lp,Vp,δp,outer⟩:=kernel J jp
  refine ⟨max G L,V,δ,lt_max_of_lt_left Gp,Vp,δp,?_⟩
  filter_upwards [st,outer] with n inner out
  intro inst M P mp std mom spec gap cap small a ac
  have nn:0≤EmpiricalCube.maxFreq n p:=by unfold EmpiricalCube.maxFreq;positivity
  obtain ⟨Z,zb,schem⟩:=level mp n P std mom spec (local_band_cut (mul_le_mul_of_nonneg_right (le_max_left ..) nn) gap)
  let high:={x:Rows n p|τ≤parentPrice p n (rowFourth x)}
  let bad:=Z ∪ high
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have hbd:=fourth_price_guard (n:=n) P mp mom τp
  have e0:=price_nonneg (p:=p) (n:=n) mp
  have zb₁:μ.real Z≤E*parentPrice p n M:=by dsimp only [parentPrice];rwa [←mul_div_assoc]
  have badbd:μ.real bad≤J*parentPrice p n M:=by
    apply (measureReal_union_le ..).trans ((add_le_add zb₁ hbd).trans _)
    dsimp only [J];nlinarith only [mul_nonneg Cp.le e0]
  apply out P mp std mom spec (local_band_cut (mul_le_mul_of_nonneg_right (le_max_right ..) nn) gap) cap small a ac _ bad badbd
  intro x hx
  have f:=schem x (fun hz=>hx (Or.inl hz))
  have smallx:parentPrice p n (rowFourth x)≤τ:=le_of_lt (lt_of_not_ge (fun hz=>hx (Or.inr hz)))
  refine ⟨⟨f.avg,f.diag,fun j=>(f.scale j).1⟩,(inner x f smallx a ac).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (price_nonneg (by unfold rowFourth;positivity))
  dsimp only [J];linarith only [Ep,show (0:ℝ)≤(1+256*p)/τ by positivity]
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.propagate_stage
