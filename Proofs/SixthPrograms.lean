import QuarticWindowSpectrum
import PrepivotPhysicalTransfer
import FirstPhysicalRank
import SixthCoverageReduction
import NativePriceOccupation
open MeasureTheory Real Set Filter
open scoped BigOperators Classical Matrix NNReal
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OrdinaryCLT EmpiricalCube EmpiricalPrice EmpiricalReservoir EmpiricalFrequency EmpiricalEndpoint
open EmpiricalTwoBands PolynomialBandShift EmpiricalGaussian EmpiricalRankEvents TrueBoundedComponent

abbrev RankSymbol (p:ℕ):=RowLaw p→ℝ→ℝ

def canonicalFactor {p:ℕ}(P:RowLaw p):Matrix (Fin p) (Fin p) ℝ:=factorOf (Matrix.of (correl P))
def sectionTwoSymbol {p:ℕ}(P:RowLaw p)(a:ℝ):ℝ:=signedCoefficient P (canonicalFactor P) (cube (factorRadius (canonicalFactor P) a)) 4 2

def seenSymbol {p n:ℕ}[NeZero n](T:RankSymbol p)(x:Rows n p)(a:ℝ):ℝ:=T (cubeParent x) a/(n:ℝ)
def phaseSymbol {p n:ℕ}[NeZero n](B:RankSymbol p)(flag:Bool)(x:Rows n p)(a:ℝ):ℝ:=if flag then seenSymbol B x a else 0

def ratePrice (n:ℕ)(M:ℝ):ℝ:=(1+M)/(n:ℝ)^2
structure NativeClass {p k:ℕ}(F:Frame p k 4)(D κ K b ρ A:ℝ)(n:ℕ)(M:ℝ)(P:RowLaw p):Prop where
  nonnegative : 0≤M
  unit : standardRows P
  moment : momentBound P 6 M
  spectrum : spectralBounds P κ K
  support : ∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n
  window : localBand F P b (A*maxFreq n p) ρ

def RawPrimitive {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p)(D κ K b ρ η:ℝ):Prop:=
  ∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),NativeClass F D κ K b ρ A n M P→
    (∀a∈Icc (η/2) (1-η/2),|rectangleMass P n (cube (factorRadius (canonicalFactor P) a))-(a+sectionTwoSymbol P a/(n:ℝ))|≤C*ratePrice n M) ∧
    ScaledRankChart (fun a=>sectionTwoSymbol P a/(n:ℝ)) η (C*sqrt (ratePrice n M)) ∧
    ScaledRankChart (fun a=>B P a/(n:ℝ)) η (C*sqrt (ratePrice n M))

/-- The two physical events are single empirical moment cubes. The ordinary
rank is assigned its signed center, and the level-adjusted cube its zero center.
The widths belong to the same raw sample; NativePriceOccupation handles their
removal for compactly continued physical charts. -/
def PhysicalPrimitive {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p)(D κ K b ρ η W:ℝ)(flag:Bool):Prop:=
  ∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),NativeClass F D κ K b ρ A n M P→∀a∈Icc η (1-η),
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    let z:=a+(if flag then 0 else B P a/(n:ℝ))
    z-μ.real (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B flag) a (-W))≤C*ratePrice n M ∧
    μ.real (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B flag) a W)-z≤C*ratePrice n M

def RankCDFProgram {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p)(D κ K b ρ η:ℝ):Prop:=
  ∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),NativeClass F D κ K b ρ A n M P→∀a∈Icc η (1-η),
    |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {x|empiricalRank x≤a}-(a+B P a/(n:ℝ))|≤C*ratePrice n M

def PrepivotProgram {p k:ℕ}[NeZero p](F:Frame p k 4)(D κ K b ρ η:ℝ):Prop:=
  ∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),NativeClass F D κ K b ρ A n M P→∀a∈Icc η (1-η),
    |coverage P (prepivot (n:=n)) a-a|≤C*ratePrice n M

theorem NativeClass.weaken {p k:ℕ}{F:Frame p k 4}{D κ K b ρ A A' M:ℝ}{n:ℕ}{P:RowLaw p}
    (input:NativeClass F D κ K b ρ A n M P)(le:A'≤A):NativeClass F D κ K b ρ A' n M P:=
  {input with window:=fun t ht=>input.window t ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right le (by unfold maxFreq;positivity))⟩}

theorem sampleFactor_canonical {p n:ℕ}[NeZero n](x:Rows n p):canonicalFactor (cubeParent x)=sampleFactor x:=by
  unfold canonicalFactor sampleFactor;rw [show correl (cubeParent x)=_ from normalized_cov x]

theorem fit_diagonal {p n:ℕ}[NeZero n](x:Rows n p){κ K:ℝ}(kp:0<κ)(spec:spectralBounds (cubeParent x) κ K)
    (std:standardRows (cubeParent x)):
    ∀j,(sampleFactor x*(sampleFactor x).transpose) j j=1:=by
  have eq:=factor_corr x kp spec
  intro j
  exact (congrFun (congrFun eq j) j).trans ((congrFun (congrFun (normalized_cov x).symm j) j).trans (std j).2)

theorem rowSixth_price {p n:ℕ}[NeZero n](x:Rows n p):ratePrice n (rowSixth x)≤4096*sixthPrice x:=by
  have one(i:Fin n):‖x i‖^6≤∑j,|x i j|^6:=by
    by_cases pp:Nonempty (Fin p)
    · letI:=pp
      have hit:∃j,‖x i‖=‖x i j‖:=by
        have h:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j=>‖x i j‖₊)
        obtain ⟨j,_,eq⟩:=h
        refine ⟨j,le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_) (norm_le_pi_norm _ _)⟩
        intro t;change (‖x i t‖₊:ℝ)≤(‖x i j‖₊:ℝ)
        exact_mod_cast (Finset.le_sup' (fun j=>‖x i j‖₊) (Finset.mem_univ t)).trans_eq eq
      obtain ⟨j,eq⟩:=hit;rw [eq,Real.norm_eq_abs]
      exact Finset.single_le_sum (f:=fun j=>|x i j|^6) (fun k _=>by positivity) (Finset.mem_univ j)
    · haveI:IsEmpty (Fin p):=not_nonempty_iff.mp pp;simp [Subsingleton.elim (x i) 0]
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  unfold ratePrice sixthPrice rowSixth samplePower
  rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have q:=mul_le_mul_of_nonneg_left s (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [div_eq_inv_mul];nlinarith only [q]

theorem ScaledRankChart.enlarge {D:ℝ→ℝ}{η u v:ℝ}(z:ScaledRankChart D η u)(uv:u≤v):ScaledRankChart D η v:=
  ⟨fun t ht=>(z.size t ht).trans uv,fun s hs t ht=>(z.variation s hs t ht).trans (mul_le_mul_of_nonneg_right uv (abs_nonneg _)),z.smooth⟩

theorem scaledPrice_sqrt {n p:ℕ}[NeZero n](x:Rows n p):sqrt (ratePrice n (rowSixth x))≤64*sqrt (sixthPrice x):=by
  have q:=sqrt_le_sqrt (rowSixth_price x)
  rw [sqrt_mul (by norm_num:0≤(4096:ℝ)), show sqrt (4096:ℝ)=64 by rw [show (4096:ℝ)=64^2 by norm_num,sqrt_sq (by norm_num:0≤(64:ℝ))]] at q;exact q

/-- One actual fitted parent inherits all of the hypotheses of the analytic
programs at a deterministic next window, including its support and spectrum. -/
theorem inherit_native {p k:ℕ}[NeZero p](F:Frame p k 4){D b ρ:ℝ}(dp:0<D)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃c u κ K:ℝ,0<c ∧ 0≤u ∧ u<1 ∧ 0<κ ∧ 0<K ∧ ∀T:ℝ,0<T→∃A H:ℝ,0<A ∧ 0<H ∧
    ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M k₁ k₂:ℝ),NativeClass F D k₁ k₂ b ρ A n M P→
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    ∃Z:Set (Rows n p),μ.real Z≤H*ratePrice n M ∧ ∀x∉Z,fitDomain D x ∧
      NativeClass F (2*(D+1)) κ K c u T n (rowSixth x) (cubeParent x):=by
  obtain ⟨c,u,cp,up,ul,inherit⟩:=standardized_fitted_window_power 2 F bp r0 r1
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (NeZero.pos p)
  let κ:=2*(1-u)/(c^2*(p:ℝ))
  have kp:0<κ:=by dsimp only [κ];exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ul)) (mul_pos (sq_pos_of_pos cp) pp)
  refine ⟨c,u,κ,p,cp,up,ul,kp,pp,?_⟩;intro T tp
  obtain ⟨A,H,ap,hp,use⟩:=inherit T tp
  obtain ⟨J,jp,fit⟩:=bounded_sixth_fit (p:=p) dp
  refine ⟨A,H+J,ap,add_pos hp jp,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ⌈c/T⌉₊)] with n nn
  intro _ P M k₁ k₂ parent μ
  obtain ⟨Z,z,win⟩:=use n P parent.unit parent.window
  let B:={x:Rows n p|¬fitDomain D x}
  have be:=fit n P parent.nonnegative parent.unit parent.moment parent.support
  refine ⟨Z∪B,(measureReal_union_le ..).trans ((add_le_add z be).trans ?_),?_⟩
  · unfold ratePrice;rw [←mul_div_assoc,←add_div];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg hp.le parent.nonnegative]
  intro x hx
  obtain ⟨hz,hb⟩:=not_or.mp hx
  have good:fitDomain D x:=Classical.not_not.mp hb
  obtain ⟨st,mom,supp⟩:=next_sixth_coordinates dp x good
  have gap:localBand F (cubeParent x) c (T*maxFreq n p) u:=(next_standard_and_window F x good.1 (win x hz good.1.1 good.1.2)).2
  have n1:1≤n:=(le_max_left ..).trans nn
  have nr:c/T≤(n:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (1:ℕ) ⌈c/T⌉₊).trans nn)
  have nm:(n:ℝ)≤maxFreq n p:=by
    change (n:ℝ)≤(n:ℝ)^(11+5*(p:ℝ))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n1:1≤(n:ℝ)) (show (1:ℝ)≤11+5*(p:ℝ) by linarith only [Nat.cast_nonneg (α:=ℝ) p])
  have fr:c≤T*maxFreq n p:=by rw [mul_comm T];exact (div_le_iff₀ tp).mp (nr.trans nm)
  exact ⟨good,by unfold rowSixth;positivity,st,mom,quartic_window_spectrum F _ cp fr ul st gap,supp,gap⟩
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.inherit_native
