import SelfNormalized.Section821Observed
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
theorem small_column {M B u γ:ℝ} {Y:ℝ} (yn:0≤Y) (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Bn:0≤B):∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → ∀(f:Vec p→ℝ), Score P f Y → projectedGap P 1 u γ → ∀(j:Fin p) {s:ℝ},|s|≤B →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Guard (k+l) Y γ u s f w₁ → Guard (k+l) Y γ u s f w₂ → Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    let N:=k+l
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (sample P N).real {x| |column x j+shift N f x-s|≤W x ∧ W x≤1} ≤
      C*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)+1/N):=by
  obtain ⟨c,cp,ac⟩:=Moving.intervals yn (L:=0) (by norm_num) up r0 r1
  let V:=24*(B+1+1)*(M+1)
  let C:=c*(6+V)
  have Vn:0≤V:=by dsimp only [V];positivity
  have Cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,Cp,?_⟩
  intro k l p _ _ _ _ bg₁ bg₂ P κ K data f sc gap j s cap w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 wi₁ wi₂ N W
  let E:Set (Rows N p):={x| |column x j+shift N f x-s|≤W x∧W x≤1}
  let ev:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have law(i:ℕ):(sample P i).tilted (fun x=>∑j':Fin i,(0:ℝ)*cut 0 (x j' j))=sample P i:=by simp
  have q:=Moving.observed (n:=N) rfl bg₁ bg₂ P sc data j j (le_refl (0:ℝ)) (a:=0) (s:=s) (L:=0)
    (by norm_num) (d:=1) zero_le_one cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2
  simp only [law,mul_zero,Finset.sum_const_zero,tilted_const,Real.exp_zero,one_mul,mul_one,abs_zero,zero_mul,zero_pow (by decide:2≠0),add_zero] at q
  have cost:(sample P N).real E≤c*(6*ev+4*(|s|+1+1)*(6*(M+1)/N)):=q wi₁ wi₂
  have sc:4*(|s|+1+1)*(6*(M+1)/(N:ℝ))≤V/N:=by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_right cap 1) 1) (by norm_num: (0:ℝ)≤4)) (by positivity:0≤6*(M+1)/(N:ℝ))).trans_eq
    dsimp only [V];ring
  apply cost.trans
  change _≤c*(6+V)*(ev+1/N)
  rw [mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ cp.le
  apply (add_le_add_left sc (6*ev)).trans
  rw [div_eq_mul_one_div V]
  have extra:0≤V*ev+6*(1/(N:ℝ)):=by positivity
  exact (le_add_of_nonneg_right extra).trans_eq (by ring)

theorem small_max {M K η u γ:ℝ} {Y:ℝ} (yn:0≤Y) (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K) (ep:0<η):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → ∀(f:Vec p→ℝ), Score P f Y → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s:ℝ},s≤3 → η≤gaussianMaxCDF A s →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Guard (k+l) Y γ u s f w₁ → Guard (k+l) Y γ u s f w₂ → Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    let N:=k+l
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (sample P N).real {x| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x} ≤
      C*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)+1/N):=by
  have te:=tendsto_cdf_atBot (gaussianReal 0 1)
  obtain ⟨b,hb⟩:=(te.eventually (eventually_lt_nhds ep)).exists
  let B:=3+|b|
  have Bn:0≤B:=by dsimp only [B];positivity
  obtain ⟨C,cp,scalar⟩:=small_column yn up r0 r1 Mn Bn
  let G:=exp (((2:ℝ)^K-1)*(-log η))
  have gp:0<G:=exp_pos _
  have tp:0<normalTail 3:=by
    have cp:=normalTailConstant_pos
    exact (show 0<normalTailConstant*exp (-(3:ℝ)^2/2)/(1+3) by positivity).trans_le (normal_tail_lower (by norm_num))
  let P0:=G/normalTail 3
  have ppos:0<P0:=div_pos gp tp
  refine ⟨P0*C+1,by positivity,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data f sc gap fac s su central w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 wi₁ wi₂ N W
  have diag(j):(∑i,A j i*A j i)=1:=(fac j j).trans ((gaussian_class_from_data P data).1 j).2
  have lb:b≤s:=by
    have one:=central.trans (WildWinnerShift.gaussian_max_marginal_tail A diag s).1
    have c:(gaussianReal 0 1).real (Iic b)<η:=by simpa only [cdf_eq_real] using hb
    exact le_of_not_ge (fun h=>not_le_of_gt c (one.trans (measureReal_mono (Iic_subset_Iic.mpr h))))
  have cap:|s|≤B:=by
    dsimp only [B];exact abs_le.mpr ⟨by linarith only [neg_abs_le b,lb],by linarith only [su,abs_nonneg b]⟩
  have size:(p:ℝ)≤P0:=by
    have den:=central_gaussian_tail_budget P A data fac Kp ep central
    have tail:normalTail 3≤normalTail s:=measureReal_mono (Ioi_subset_Ioi su)
    exact (le_div_iff₀ tp).mpr ((mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg p)).trans den)
  let m:ℝ:=N
  let ev:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  let E:=fun j:Fin p=>{x:Rows N p| |column x j+shift N f x-s|≤W x ∧ W x≤1}
  let Bad:Set (Rows N p):={x|1<W x}
  have sub:{x:Rows N p| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x}⊆(⋃j,E j)∪Bad:=by
    intro x close
    by_cases w:W x≤1
    · obtain ⟨j,_,eq⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p)) (column x)
      change OrdinaryWildThreeHalves.score x=column x j at eq
      apply Or.inl;apply Set.mem_iUnion.mpr;refine ⟨j,?_,w⟩;rwa [←eq]
    · exact Or.inr (lt_of_not_ge w)
  have each(j):(sample P N).real (E j)≤C*(ev+1/m):=
    scalar bal₁ bal₂ P data f sc gap j cap w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 wi₁ wi₂
  have priced:=(measureReal_iUnion_fintype_le (μ:=sample P N) E).trans (sum_le_sum (s:=Finset.univ) fun j _=>each j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at priced
  have risk:(sample P N).real Bad≤ev:=by
    have z:=plain_width_risk P w₁ w₂ wi₁ wi₂ wn₁ wn₂ (show (0:ℝ)<1 by norm_num)
    simpa only [div_one] using z
  have nn:0≤1/m:=by dsimp only [m];positivity
  apply ((measureReal_mono sub).trans (measureReal_union_le ..)).trans ((add_le_add priced risk).trans _)
  change (p:ℝ)*(C*(ev+1/m))+ev≤(P0*C+1)*(ev+1/m)
  convert add_le_add (mul_le_mul_of_nonneg_right size (mul_nonneg cp.le (add_nonneg en nn))) (le_add_of_nonneg_right (a:=ev) nn) using 1;ring
end OrdinaryWildThreeHalves.EvenFit.Moving
