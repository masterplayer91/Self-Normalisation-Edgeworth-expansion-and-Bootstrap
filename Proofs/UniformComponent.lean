import EmpiricalComponentInheritance
open MeasureTheory ProbabilityTheory Real Finset MvPolynomial Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.PolynomialBandShift
open EmpiricalFrequency EmpiricalTwoBands
theorem uniform_centered_two_level {Ω:Type*} [MeasurableSpace Ω]
    {p k d:ℕ}(F:Frame p k d)(K D b ρ e:ℝ)(ep:0<e)(e1:e≤1):
    ∃C L:ℝ,1≤C ∧ 0<L ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→V p),Measurable Y→(∀y,‖Y y‖≤K)→∀(n:ℕ)[NeZero n](R:ℝ),0≤R →
    (∀t∈band b R, ‖∫y,liftedPhase (features F) t (Y y) ∂μ‖≤ρ) →
    ∃ E:Set (Fin n→Ω), (Measure.pi (fun _:Fin n=>μ)).real E≤cost n k L R e ∧
    ∀x:Fin n→Ω,x∉E →
      (∀m:V p,‖m‖≤D → ∀t∈band (C*b) (R/C),
        ‖EmpiricalFrequency.average (liftedPhase (features F) t) (fun i=>Y (x i)+m)‖<ρ+3*e) ∧
      ∃E':Set (Fin n→Fin n),(Measure.pi (fun _:Fin n=>indexLaw n)).real E'≤cost n k L R e ∧
      ∀σ:Fin n→Fin n,σ∉E' → ∀m:V p,‖m‖≤D → ∀t∈band (C*b) (R/C),
        ‖EmpiricalFrequency.average (liftedPhase (features F) t) (fun i=>Y (x (σ i))+m)‖<(ρ+3*e)+3*e:=by
  obtain ⟨U,U0,ub⟩:=bounded_features F K
  obtain ⟨C,C1,move⟩:=bounded_distortion F D
  have Cp:0<C:=by linarith
  let L:=1+2*(k:ℝ)*U/e
  have Lp:0<L:=by dsimp [L];positivity
  have mesh:2*(k:ℝ)*U≤e*L:=by dsimp [L];field_simp; nlinarith
  refine ⟨C,L,C1,Lp,?_⟩
  intro μ _ Y ym bound n inst R R0 gap
  let v:=fun i y=>features F i (Y y)
  have vm(i):Measurable (v i):=by
    change Measurable ((features F i) ∘ Y)
    apply Measurable.comp _ ym
    unfold features;simp only [eval_monomial,one_mul,Finsupp.prod];fun_prop
  have box(t:V k)(ht:t∈band b R)(i):|t i|≤R:=(norm_le_pi_norm t i).trans ht.2
  have inside(m:V p)(hm:‖m‖≤D)(t:V k)(ht:t∈band (C*b) (R/C)):
      shiftFreq F m t∈band b R:=by
    have a:=move m hm t
    exact ⟨(le_of_mul_le_mul_left ((show C*b≤‖t‖ from ht.1).trans a.2) Cp),
      a.1.trans (by simpa only [mul_comm C] using (le_div_iff₀ Cp).mp ht.2)⟩
  obtain ⟨raw,child⟩:=two_level μ n k v vm U R L ρ e U0 R0 Lp ep e1 (fun i y=>ub _ (bound y) i) mesh (band b R) box gap
  refine ⟨bad v (band b R) (ρ+3*e),raw,?_⟩
  intro x hx
  constructor
  · intro m hm t ht
    rw [phase_recenter]
    apply lt_of_not_ge;intro h;exact hx ⟨_,inside m hm t ht,h⟩
  · refine ⟨_,child x hx,?_⟩
    intro σ good m hm t ht
    rw [phase_recenter]
    apply lt_of_not_ge;intro h;exact good ⟨_,inside m hm t ht,h⟩
end SelfNormalized.PolynomialBandShift
namespace SelfNormalized.TrueBoundedComponent
open EmpiricalTwoBands EmpiricalFrequency PolynomialBandShift
theorem uniform_component {Ω:Type*} [MeasurableSpace Ω] {p k d:ℕ}(F:Frame p k d)
    (K D b ρ e:ℝ)(K0:0≤K)(ep:0<e)(e3:3*e<1):
    ∃C L:ℝ,1≤C ∧ 0<L ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→V p),Measurable Y→
      (∫y,flag K (Y y) ∂μ≤e)→∀(n:ℕ)[NeZero n](R:ℝ),0≤R →
      (∀t∈band b R,‖∫y,phase F t (Y y) ∂μ‖≤ρ) →
      ∃E:Set (Fin n→Ω), (Measure.pi (fun _:Fin n=>μ)).real E≤budget n k L R e ∧
      ∀x:Fin n→Ω,x∉E →
      goodSample F K D (C*b) (R/C) (ρ+9*e) (2*e) (fun i=>Y (x i)) ∧
      ∃E':Set (Fin n→Fin n),(Measure.pi (fun _:Fin n=>indexLaw n)).real E'≤budget n k L R e ∧
      ∀σ:Fin n→Fin n,σ∉E' →
        goodSample F K D (C*b) (R/C) (ρ+14*e) (3*e) (fun i=>Y (x (σ i))):=by
  have e1:e≤1:=by linarith
  obtain ⟨C,L,C1,Lp,outer0⟩:=uniform_centered_two_level (Ω:=Ω) F K D b (ρ+2*e) e ep e1
  refine ⟨C,L,C1,Lp,?_⟩
  intro μ _ Y ym tail
  let f:=fun y=>win K (Y y)
  let M:=fun y=>flag K (Y y)
  have mm:Measurable M:=(flag_meas K).comp ym
  have mn(y):0≤M y:=by unfold M flag;split <;>norm_num
  have mp(y):M y≤1:=by unfold M flag;split <;>norm_num
  have bound(y):‖f y‖≤K:=by unfold f win;split <;>simp_all
  have outer:=outer0 μ f ((win_meas K).comp ym) bound
  intro n inn R Rp gap
  have npos:=NeZero.pos n
  have winGap(t)(ht:t∈band b R):‖∫y,phase F t (f y) ∂μ‖≤ρ+2*e:=
    (win_mean μ F Y ym K t).trans (by linarith only [gap t ht,tail])
  obtain ⟨E,hE,good⟩:=outer n R Rp winGap
  let A:Set (Fin n→Ω):={x| e+e≤markFrac (fun i=>M (x i))}
  have sA: (Measure.pi (fun _:Fin n=>μ)).real A≤Real.exp (-(n:ℝ)*e^2/16):=
    fraction_concentration μ npos M mm mn mp e e tail ep.le e1
  refine ⟨E∪A,(measureReal_union_le E A).trans (add_le_add hE sA),?_⟩
  intro x hx
  have s:markFrac (fun i=>M (x i))<2*e:=by
    have h:¬(e+e≤markFrac (fun i=>M (x i))):=fun hy=>hx (Or.inr hy)
    linarith only [lt_of_not_ge h]
  obtain ⟨first,E',size,second⟩:=good x (fun h=>hx (Or.inl h))
  constructor
  · refine ⟨s,?_⟩
    intro m hm t ht
    have a:=first m hm t ht
    have m0:markFrac (fun i=>flag K (Y (x i)))<1:=by change markFrac (fun i=>M (x i))<1;linarith
    have w:=kept_win F K npos (fun i=>Y (x i)) t m m0
    change ‖kept F K (fun i=>Y (x i)) t m‖≤‖EmpiricalFrequency.average (liftedPhase (features F) t) (fun i=>f (x i)+m)‖+2*markFrac (fun i=>M (x i)) at w
    linarith
  · let A':Set (Fin n→Fin n):={σ|2*e+e≤markFrac (fun i=>M (x (σ i)))}
    have ge:(∫ i,M (x i) ∂indexLaw n)≤2*e:=by rw [index_real];exact s.le
    have wA':(Measure.pi (fun _:Fin n=>indexLaw n)).real A'≤Real.exp (-(n:ℝ)*e^2/16):=
      fraction_concentration (indexLaw n) npos (fun i=>M (x i)) (measurable_of_finite _)
        (fun i=>mn (x i)) (fun i=>mp (x i)) (2*e) e ge ep.le e1
    refine ⟨E'∪A',(measureReal_union_le E' A').trans (add_le_add size wA'),?_⟩
    intro σ hσ
    have s':markFrac (fun i=>M (x (σ i)))<3*e:=by
      have h:¬(2*e+e≤markFrac (fun i=>M (x (σ i)))):=fun z=>hσ (Or.inr z)
      linarith only [lt_of_not_ge h]
    refine ⟨s',?_⟩
    intro m hm t ht
    have a:=second σ (fun z=>hσ (Or.inl z)) m hm t ht
    have w:=kept_win F K npos (fun i=>Y (x (σ i))) t m (s'.trans e3)
    change ‖kept F K (fun i=>Y (x (σ i))) t m‖≤‖EmpiricalFrequency.average (liftedPhase (features F) t) (fun i=>f (x (σ i))+m)‖+2*markFrac (fun i=>M (x (σ i))) at w
    linarith
end SelfNormalized.TrueBoundedComponent
#print axioms SelfNormalized.TrueBoundedComponent.uniform_component
