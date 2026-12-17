import SixthProgramStages
open MeasureTheory Real Set Filter
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OrdinaryCLT EmpiricalCube EmpiricalPrice EmpiricalReservoir EmpiricalEndpoint
open EmpiricalTwoBands PolynomialBandShift EmpiricalGaussian EmpiricalRankEvents

theorem second_chosen_program {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p){D κ K b ρ η k₁ k₂ c u:ℝ}
    (ep:0<η)(kp:0<k₁)(child:ChosenPass F D b ρ k₁ k₂ c u)
    (raw:RawPrimitive F B (2*(D+1)) k₁ k₂ c u η)
    (first:RankCDFProgram F B (2*(D+1)) k₁ k₂ c u (η/2))
    (physical:∀W:ℝ,0<W→PhysicalPrimitive F B D κ K b ρ η W true):
    PrepivotProgram F D κ K b ρ η:=by
  obtain ⟨A,C,ap,Cp,rawAt⟩:=raw
  obtain ⟨A',C',ap',Cp',firstAt⟩:=first
  obtain ⟨G,L,gp,lp,childAt⟩:=child (max A A') (ap.trans_le (le_max_left ..))
  let H:=4096*(C+C')
  have hp:0<H:=by dsimp only [H];positivity
  let W:=sixthRankWidth H
  have wp:0<W:=by dsimp only [W,sixthRankWidth];positivity
  obtain ⟨E,J,e₀,jp,physicalAt⟩:=physical W wp
  obtain ⟨δ,δp,coverageAt⟩:=prepivot_physical_transfer (p:=p) ep hp.le
  let T:=J+L+(1+(p:ℝ))/δ
  refine ⟨max G E,T,gp.trans_le (le_max_left ..),by dsimp only [T];positivity,?_⟩
  filter_upwards [rawAt,firstAt,childAt,physicalAt] with n hraw hfirst hchild hphy
  intro _ P M base a ac
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨Z,zb,pass⟩:=hchild P M κ K (base.weaken (le_max_left ..))
  have pe:=hphy P M (base.weaken (le_max_right ..)) a ac
  let obs:=seenSymbol (p:=p) (n:=n) sectionTwoSymbol;let corr:=seenSymbol (n:=n) B
  have h:=coverageAt n P M base.moment a ac obs corr Z (L*(1+M)) (J*(1+M)) a
    (by simpa only [ratePrice,mul_div_assoc] using zb) (by
      intro x xz _
      obtain ⟨good,Px⟩:=pass x xz
      obtain ⟨R,A₁,B₁⟩:=hraw (cubeParent x) (rowSixth x) (Px.weaken (le_max_left ..))
      have scale:64*C≤H:=by dsimp only [H];linarith only [Cp,Cp']
      have rr:=raw_fitted_data x ep Cp.le (show 4096*C≤H by dsimp only [H];linarith only [Cp']) good kp Px.spectrum Px.unit R
      refine ⟨fit_diagonal x kp Px.spectrum Px.unit,scaled_fit_chart x Cp.le scale _ A₁,scaled_fit_chart x Cp.le scale _ B₁,rr,?_⟩
      intro t ct
      have dd(j):varianceScale x j≠0:=ne_of_gt ((by norm_num:0<(1/2:ℝ)).trans_le (good.1.2 j).1)
      have same:=conditional_outer_rank_law x (varianceScale x) dd (Iic t) measurableSet_Iic
      change empirical x {y|empiricalRank y≤t}=_ at same;rw [same]
      have r:=hfirst (cubeParent x) (rowSixth x) (Px.weaken (le_max_right ..)) t ct
      apply r.trans ((mul_le_mul_of_nonneg_left (rowSixth_price x) Cp'.le).trans _)
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (by dsimp only [H];linarith only [Cp]) (sixthPrice_pos x).le)
    (by simpa only [phaseSymbol,if_true,ratePrice,mul_div_assoc,add_zero,obs,corr,W] using pe)
  apply h.trans
  have mc:1+(p:ℝ)*M≤(1+(p:ℝ))*(1+M):=by nlinarith only [base.nonnegative,Nat.cast_nonneg (α:=ℝ) p]
  unfold ratePrice T;rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have price:=div_le_div_of_nonneg_right mc δp.le
  rw [add_mul,add_mul,div_mul_eq_mul_div];linarith only [price]

/-- Evaluate the inclusive first-rank CDF under the actual conditional parent
and pass it to the strict outer comparison. There is no external sample. -/
theorem second_native_program {p k:ℕ}[NeZero p](F:Frame p k 4)(B:RankSymbol p){D κ K b ρ η:ℝ}
    (dp:0<D)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ep:0<η)
    (raw:∀k₁ k₂ c u:ℝ,0<k₁ → 0<k₂ → 0<c → 0≤u → u<1 → RawPrimitive F B (2*(D+1)) k₁ k₂ c u η)
    (first:∀k₁ k₂ c u:ℝ,0<k₁ → 0<k₂ → 0<c → 0≤u → u<1 → RankCDFProgram F B (2*(D+1)) k₁ k₂ c u (η/2))
    (physical:∀W:ℝ,0<W → PhysicalPrimitive F B D κ K b ρ η W true):
    PrepivotProgram F D κ K b ρ η:=by
  obtain ⟨c,u,k₁,k₂,cp,up,ul,kp,Kp,child⟩:=inherit_native F dp bp r0 r1
  exact second_chosen_program F B ep kp child (raw k₁ k₂ c u kp Kp cp up ul) (first k₁ k₂ c u kp Kp cp up ul) physical

theorem prepivot_rate_from_program (p:ℕ)[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(eh:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1)
    (program:∀k:ℕ,∀F:Frame p k 4,∀D i I c u:ℝ,0<D → 0 < i → 0 < I → 0<c → 0≤u → u<1 → PrepivotProgram F D i I c u η):
    FixedEmpiricalRate p (fun _ _=>prepivot) 6 2 η M κ K b ρ 4:=by
  apply sixth_coverage_from_bounded p 4 .prepivotAbsolute ep eh mp kp Kp bp r1
  intro D U i I c u dp Up ip Ip cp up ul
  obtain ⟨k,⟨F⟩⟩:=frame_exists p 4
  have prog:=program k F D i I c u dp ip Ip cp up ul
  obtain ⟨A,C,ap,Cp,ev⟩:=prog
  obtain ⟨N,g⟩:=eventually_atTop.mp ev
  let V:=1+(N:ℝ)^2+C*(1+U)
  refine ⟨V,by dsimp only [V];positivity,?_⟩
  intro n _ P std mom spec gap supp a ac
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  by_cases big:N≤n
  · have loc:localBand F P c (A*maxFreq n p) u:=fun t ht=>EmpiricalTube.liftGap_frame F P cp.le gap t ht.1
    apply (g n big P U ⟨Up,std,mom,spec,supp,loc⟩ a ac).trans
    unfold ratePrice V;rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (sq_nonneg _);nlinarith only [sq_nonneg (N:ℝ)]
  · have obs:0≤coverage P (prepivot (n:=n)) a∧coverage P (prepivot (n:=n)) a≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
    have crude:|coverage P (prepivot (n:=n)) a-a|≤1:=abs_le.mpr ⟨by linarith only [ac.2,ep,obs.1],by linarith only [ac.1,ep,obs.2]⟩
    apply crude.trans ((one_le_div (sq_pos_of_pos np)).mpr _)
    have nn:(n:ℝ)≤N:=by exact_mod_cast (le_of_lt (lt_of_not_ge big))
    dsimp only [V];nlinarith only [pow_le_pow_left₀ np.le nn 2,mul_nonneg Cp.le (by linarith only [Up]:0≤1+U)]

/-- Kernel-level reduction of the stated Theorem 3.4 to the uniform physical
raw cube and smooth fitted single-sample cube estimates. The two primitive
inputs contain no coverage or conditional empirical-rank assumption. -/
theorem prepivot_rate_from_native_primitives (p:ℕ)[NeZero p](B:RankSymbol p){η M κ K b ρ:ℝ}
    (ep:0<η)(eh:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1)
    (raw:∀k:ℕ,∀F:Frame p k 4,∀D i I c u e:ℝ,0<D → 0 < i → 0 < I → 0<c → 0≤u → u<1 → 0<e → e≤1/2 → RawPrimitive F B D i I c u e)
    (physical:∀k:ℕ,∀F:Frame p k 4,∀D i I c u e W:ℝ,0<D → 0 < i → 0 < I → 0<c → 0≤u → u<1 → 0<e → e≤1/2 → 0<W → ∀flag,PhysicalPrimitive F B D i I c u e W flag):
    FixedEmpiricalRate p (fun _ _=>prepivot) 6 2 η M κ K b ρ 4:=by
  apply prepivot_rate_from_program p ep eh mp kp Kp bp r1
  intro k F D i I c u dp ip Ip cp up ul
  have dp':0<2*(D+1):=by positivity
  exact second_native_program F B (κ:=i) (K:=I) dp cp up ul ep
    (fun l L d t lp Lp dd t0 tu=>raw k F _ l L d t _ dp' lp Lp dd t0 tu ep eh)
    (fun l L d t lp Lp dd t0 tu=>first_native_program F B dp' dd t0 tu (half_pos ep)
      (fun e E f v e0 E0 f0 vl vu=>raw k F _ e E f v _ (by positivity) e0 E0 f0 vl vu (half_pos ep) (by linarith only [ep,eh]))
      (fun W wp=>physical k F _ l L d t _ W dp' lp Lp dd t0 tu (half_pos ep) (by linarith only [ep,eh]) wp false))
    (fun W wp=>physical k F _ i I c u _ W dp ip Ip cp up ul ep eh wp true)

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.first_native_program
#print axioms SelfNormalized.EmpiricalPrepivot.second_native_program
#print axioms SelfNormalized.EmpiricalPrepivot.prepivot_rate_from_native_primitives
