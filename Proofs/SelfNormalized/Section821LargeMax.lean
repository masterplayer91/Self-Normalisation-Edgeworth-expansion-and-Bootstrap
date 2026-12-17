import SelfNormalized.Section821Large
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
theorem large_max {M K η L Z0 u γ:ℝ} {Y:ℝ} (yn:0≤Y) (up:0<u) (r0:0≤γ) (r1:γ<1) (ln:0≤L) (Mn:0≤M) (Zn:0≤Z0) (Kp:0<K) (ep:0<η):
    ∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → ∀(f:Vec p→ℝ), Score P f Y → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d h:ℝ},3≤s → η≤gaussianMaxCDF A s → s^3/sqrt (k+l:ℕ)≤ρ →
    0<h → (s/sqrt (k+l:ℕ))*h≤L → s*sqrt (k+l:ℕ)/h^3≤Z0 → 0≤d →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Guard (k+l) Y γ u s f w₁ → Guard (k+l) Y γ u s f w₂ →
    let N:=k+l
    let τ:=fun m (j:Fin p)=>(sample P m).tilted (fun x=>∑i,(s/sqrt N)*cut h (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (∀j, Integrable w₁ (τ k j) ∧ Integrable w₂ (τ l j) ∧
      (∫x,w₁ x ∂τ k j)+(∫x,w₂ x ∂τ l j)≤d) →
    Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    (sample P N).real {x| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x}
      ≤C*((1+sqrt (2*log p))*(d+s^3/N)+N/h^4) + 8*s*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)):=by
  obtain ⟨ρ,C,rp,cp,scalar⟩:=large_column yn up r0 r1 ln Mn Zn
  let V:=centralSlabConstant K η
  let C':=sqrt (2*π)*V
  have Vp:0<V:=by
    dsimp only [V,centralSlabConstant]
    have h:=normalTailConstant_pos
    positivity
  have C'p:0<C':=by dsimp only [C'];positivity
  let G:=exp (((2:ℝ)^K-1)*(-log η))
  let H:=2*G/normalTailConstant
  have gp:0<G:=exp_pos _
  have hp:0<H:=div_pos (mul_pos (by norm_num) gp) normalTailConstant_pos
  refine ⟨ρ,C*(C'+H),rp,by positivity,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data f sc gap fac s d h hs central range hpos lever bias dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 N τ W widths i₁ i₂
  let E:=fun j:Fin p=>{x:Rows N p| |column x j+shift N f x-s|≤W x ∧ W x≤1/(8*s)}
  have sub:{x:Rows N p| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x ∧ W x≤1/(8*s)}⊆⋃j,E j:=by
    rintro x ⟨close,cap⟩
    obtain ⟨j,_,eq⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p)) (column x)
    change OrdinaryWildThreeHalves.score x=column x j at eq
    apply Set.mem_iUnion.mpr;refine ⟨j,?_,cap⟩;rwa [←eq]
  let z:=exp (-(s^2)/2)
  have zp:0<z:=exp_pos _
  have each(j): (sample P N).real (E j)≤C*z*(d+s^3/N+N/(s*h^4)):=by
    have h:=scalar bal₁ bal₂ P data f sc gap j hs range hpos lever bias w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 (widths j).1 (widths j).2.1
    apply h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right (widths j).2.2 _) _) (mul_nonneg cp.le zp.le))
  have zsum:=((measureReal_mono (μ:=sample P N) sub).trans (measureReal_iUnion_fintype_le E)).trans (sum_le_sum (s:=Finset.univ) fun j _=>each j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at zsum
  let D:=1+sqrt (2*log (p:ℝ))
  have dens:=central_gaussian_marginal_density P A data fac Kp ep central (le_refl s)
  rw [WildCountSupport.ScalarEdgeworth.density_closed] at dens
  have sqp:0<sqrt (2*π):=by positivity
  have g:(p:ℝ)*z≤C'*D:=by
    change (p:ℝ)*((sqrt (2*π))⁻¹*z)≤V*D at dens
    calc (p:ℝ)*z =sqrt (2*π)*((p:ℝ)*((sqrt (2*π))⁻¹*z)):=by field_simp
         _ ≤sqrt (2*π)*(V*D):=mul_le_mul_of_nonneg_left dens sqp.le
         _ =_:=by dsimp only [C'];ring
  have one:1≤s:=by linarith
  have sp:0<s:=by linarith
  let c:=normalTailConstant
  have cp0:0<c:=normalTailConstant_pos
  have mills:=normal_tail_lower sp.le
  have den:=central_gaussian_tail_budget P A data fac Kp ep central
  have price:(p:ℝ)*z/s≤H:=by
    have j: (p:ℝ)*(c*z/(1+s))≤G:=(mul_le_mul_of_nonneg_left mills (Nat.cast_nonneg _)).trans den
    have f:(p:ℝ)*(c*z)≤G*(1+s):=(div_le_iff₀ (by positivity)).mp (by rwa [mul_div_assoc])
    have e:((p:ℝ)*z/s)*c≤2*G:=by
      apply (le_of_mul_le_mul_right (a:=s) _ sp)
      calc (p*z/s)*c*s=(p:ℝ)*(c*z):=by field_simp;ring
           _ ≤G*(1+s):=f
           _ ≤_:=by nlinarith only [mul_le_mul_of_nonneg_left one gp.le]
    exact (le_div_iff₀ cp0).mpr e
  have pos:0≤C*(d+s^3/N):=by positivity
  have pos2:0≤C*(N/h^4):=by positivity
  have left:=mul_le_mul_of_nonneg_right g pos
  have right:=mul_le_mul_of_nonneg_right price pos2
  have high:(sample P N).real {x| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x ∧ W x≤1/(8*s)}≤
      C*(C'+H)*(D*(d+s^3/N)+N/h^4):=by
    apply zsum.trans
    have eq:(p:ℝ)*(C*z*(d+s^3/N+N/(s*h^4)))=(p*z)*(C*(d+s^3/N))+(p*z/s)*(C*(N/h^4)):=by field_simp;ring
    rw [eq];apply (add_le_add left right).trans
    have a:C'≤C'+H:=le_add_of_nonneg_right hp.le
    have b:H≤C'+H:=le_add_of_nonneg_left C'p.le
    have dpos:0≤D:=by dsimp only [D];positivity
    calc (C'*D)*(C*(d+s^3/N))+H*(C*(N/h^4))≤((C'+H)*D)*(C*(d+s^3/N))+(C'+H)*(C*(N/h^4)):=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a dpos) pos) (mul_le_mul_of_nonneg_right b pos2)
         _ =_:=by ring
  have sub':{x:Rows N p| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x}⊆{x| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x ∧ W x≤1/(8*s)}∪{x|1/(8*s)<W x}:=by
    intro x hx;rcases le_or_gt (W x) (1/(8*s)) with good|bad;exact Or.inl ⟨hx,good⟩;exact Or.inr bad
  have risk:=plain_width_risk P w₁ w₂ i₁ i₂ wn₁ wn₂ (one_div_pos.mpr (show 0<8*s by positivity))
  apply ((measureReal_mono (μ:=sample P N) sub').trans (measureReal_union_le ..)).trans
  exact add_le_add high (risk.trans_eq (by rw [div_div_eq_mul_div,div_one,mul_comm]))
end OrdinaryWildThreeHalves.EvenFit.Moving
