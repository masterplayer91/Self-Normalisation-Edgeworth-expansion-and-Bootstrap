import SixthPrograms
open MeasureTheory Real Set Filter
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OrdinaryCLT EmpiricalCube EmpiricalPrice EmpiricalReservoir EmpiricalEndpoint
open EmpiricalTwoBands PolynomialBandShift EmpiricalGaussian EmpiricalRankEvents

theorem ratePrice_pos {n:ℕ}[NeZero n]{M:ℝ}(mp:0≤M):0<ratePrice n M:=by have nn:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n);unfold ratePrice;positivity

theorem scaled_fit_chart {p n:ℕ}[NeZero n](x:Rows n p){η C H:ℝ}(cp:0≤C)(hd:64*C≤H)(r:RankSymbol p)
    (ch:ScaledRankChart (fun a=>r (cubeParent x) a/(n:ℝ)) η (C*sqrt (ratePrice n (rowSixth x)))):
    ScaledRankChart (seenSymbol r x) η (H*sqrt (sixthPrice x)):=by
  apply ch.enlarge
  apply (mul_le_mul_of_nonneg_left (scaledPrice_sqrt x) cp).trans
  simpa only [←mul_assoc,mul_comm C 64] using mul_le_mul_of_nonneg_right hd (sqrt_nonneg _)

theorem raw_fitted_data {p n:ℕ}[NeZero p][NeZero n](x:Rows n p){D η C H κ K:ℝ}(ep:0<η)(cp:0≤C)(hd:4096*C≤H)
    (g:fitDomain D x)(kp:0<κ)(spec:spectralBounds (cubeParent x) κ K)(st:standardRows (cubeParent x))
    (raw:∀a∈Icc (η/2) (1-η/2),|rectangleMass (cubeParent x) n (cube (factorRadius (canonicalFactor (cubeParent x)) a))-(a+sectionTwoSymbol (cubeParent x) a/(n:ℝ))|≤C*ratePrice n (rowSixth x)):
    ∀t∈Icc (η/2) (1-η/2),|fittedCubeCDF x (radiusCDF (sampleFactor x)) t-(t+seenSymbol sectionTwoSymbol x t)|≤H*sixthPrice x:=by
  intro t ht
  have ps(j):0 < inSample x j j:=by
    by_contra! le;have eq:varianceScale x j=0:=by simp [varianceScale,sqrt_eq_zero_of_nonpos le]
    have v:1/2≤varianceScale x j:=(g.1.2 j).1;rw [eq] at v;norm_num at v
  rw [physical_fitted_rank x _ (fit_diagonal x kp spec st) ps (half_pos ep) ((half_pos ep).trans_le ht.1) ht.2]
  have b:=raw t ht;rw [sampleFactor_canonical] at b
  apply b.trans ((mul_le_mul_of_nonneg_left (rowSixth_price x) cp).trans _)
  rw [←mul_assoc,mul_comm C 4096];exact mul_le_mul_of_nonneg_right hd (sixthPrice_pos x).le

theorem sandwich_price {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ](E Lo Hi Bad:Set Ω)
    (z s e:ℝ)(bl:μ.real Bad≤s)(band: z-μ.real Lo≤e ∧ μ.real Hi-z≤e)
    (conn:∀x∉Bad,(x∈Lo→x∈E) ∧ (x∈E→x∈Hi)):|μ.real E-z|≤e+s:=by
  have l:Lo⊆E∪Bad:=by intro x hx;by_cases b:x∈Bad;exact Or.inr b;exact Or.inl ((conn x b).1 hx)
  have h:E⊆Hi∪Bad:=by intro x hx;by_cases b:x∈Bad;exact Or.inr b;exact Or.inl ((conn x b).2 hx)
  have le₁:μ.real Lo≤μ.real E+s:=(measureReal_mono l).trans ((measureReal_union_le ..).trans (add_le_add_left bl _))
  have le₂:μ.real E≤μ.real Hi+s:=(measureReal_mono h).trans ((measureReal_union_le ..).trans (add_le_add_left bl _))
  exact abs_le.mpr ⟨by linarith only [le₁,band.1],by linarith only [le₂,band.2]⟩

/-- A deterministic specification of one genuine fitted-parent transition.
Its support and spectrum are chosen before any coefficient or frequency
amplitude. Constants are required uniformly over all fitted sixth budgets. -/
def ChosenPass {p k:ℕ}(F:Frame p k 4)(D b ρ i I c u:ℝ):Prop:=
  ∀T:ℝ,0<T→∃A H:ℝ,0<A ∧ 0<H ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M k₁ k₂:ℝ),NativeClass F D k₁ k₂ b ρ A n M P→
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    ∃Z:Set (Rows n p),μ.real Z≤H*ratePrice n M ∧ ∀x∉Z,fitDomain D x ∧ NativeClass F (2*(D+1)) i I c u T n (rowSixth x) (cubeParent x)

theorem first_chosen_program {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p){D κ K b ρ η k₁ k₂ c u:ℝ}
    (ep:0<η)(kp:0<k₁)(child:ChosenPass F D b ρ k₁ k₂ c u)
    (raw:RawPrimitive F B (2*(D+1)) k₁ k₂ c u η)
    (physical:∀W:ℝ,0<W→PhysicalPrimitive F B D κ K b ρ η W false):RankCDFProgram F B D κ K b ρ η:=by
  obtain ⟨A,C,ap,Cp,rawAt⟩:=raw
  obtain ⟨G,L,gp,lp,childAt⟩:=child A ap
  let H:=4096*C
  have hp:0<H:=by dsimp only [H];positivity
  let W:=sixthRankWidth H
  have wp:0<W:=by dsimp only [W,sixthRankWidth];positivity
  obtain ⟨E,J,e₀,jp,physicalAt⟩:=physical W wp
  obtain ⟨δ,δp,gate⟩:=sixth_rank_gate ep hp.le
  let T:=J+L+(1+(p:ℝ))/δ
  refine ⟨max G E,T,gp.trans_le (le_max_left ..),by dsimp only [T];positivity,?_⟩
  filter_upwards [rawAt,childAt,physicalAt] with n hraw hchild hphy
  intro _ P M base a ac
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨Z,zb,pass⟩:=hchild P M κ K (base.weaken (le_max_left ..))
  have pe:=hphy P M (base.weaken (le_max_right ..)) a ac
  let Bad:=Z∪{x:Rows n p|δ≤sixthPrice x}
  have tail:=sixthPrice_tail (n:=n) P base.moment δp
  have bd:μ.real Bad≤L*ratePrice n M+((1+p*M)/δ)/(n:ℝ)^2:=(measureReal_union_le ..).trans (add_le_add zb tail)
  have cb:=sandwich_price μ {x:Rows n p|empiricalRank x≤a}
    (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B false) a (-W))
    (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B false) a W) Bad
    (a+B P a/(n:ℝ)) _ (J*ratePrice n M) bd pe (by
      intro x safe;obtain ⟨xz,xs⟩:=not_or.mp safe
      obtain ⟨good,Px⟩:=pass x xz
      obtain ⟨R,A₁,_⟩:=hraw (cubeParent x) (rowSixth x) Px
      have ch:=scaled_fit_chart x Cp.le (show 64*C≤H by dsimp only [H];linarith only [Cp]) sectionTwoSymbol A₁
      have rr:=raw_fitted_data x ep Cp.le (le_refl H) good kp Px.spectrum Px.unit R
      have w:=first_physical_brackets x _ ep ac hp.le (sixthPrice_pos x) (gate _ (sixthPrice_pos x).le (le_of_not_ge xs))
        (fit_diagonal x kp Px.spectrum Px.unit) ch rr
      constructor
      · intro l;apply (w.1 ?_).le
        simpa only [physicalRankEvent,Set.mem_setOf_eq,phaseSymbol,Bool.false_eq_true,if_false,sub_zero,neg_mul,sub_eq_add_neg,neg_zero,add_zero,W] using l
      · intro h;have q:=(w.2 h).le
        simpa only [physicalRankEvent,Set.mem_setOf_eq,phaseSymbol,Bool.false_eq_true,if_false,sub_zero,W] using q)
  apply cb.trans
  change J*ratePrice n M+(L*ratePrice n M+((1+p*M)/δ)/(n:ℝ)^2)≤T*ratePrice n M
  have mc:1+(p:ℝ)*M≤(1+(p:ℝ))*(1+M):=by nlinarith only [base.nonnegative,Nat.cast_nonneg (α:=ℝ) p]
  have price:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right mc δp.le) (sq_nonneg (n:ℝ))
  unfold ratePrice T;convert add_le_add_left (add_le_add_left price _) _ using 1 <;>ring

/-- A primitive population raw-cube expansion plus an ordinary physical
critical event yields the *actual inclusive first-rank* expansion. In
particular this theorem applies again with Qx as the generating law. -/
theorem first_native_program {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p){D κ K b ρ η:ℝ}
    (dp:0<D)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ep:0<η)
    (raw:∀k₁ k₂ c u:ℝ,0<k₁→0<k₂→0<c→0≤u→u<1→RawPrimitive F B (2*(D+1)) k₁ k₂ c u η)
    (physical:∀W:ℝ,0<W→PhysicalPrimitive F B D κ K b ρ η W false):
    RankCDFProgram F B D κ K b ρ η:=by
  obtain ⟨c,u,k₁,k₂,cp,up,ul,kp,Kp,child⟩:=inherit_native F dp bp r0 r1
  exact first_chosen_program F B ep kp child (raw k₁ k₂ c u kp Kp cp up ul) physical

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.first_native_program
