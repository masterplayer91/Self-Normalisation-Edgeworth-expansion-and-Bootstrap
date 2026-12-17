import EmpiricalComponentPhase
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TrueBoundedComponent
open EmpiricalTwoBands EmpiricalFrequency PolynomialBandShift

def budget (n k:ℕ)(L R e:ℝ):ℝ:=cost n k L R e+Real.exp (-(n:ℝ)*e^2/16)
def goodSample {p k d n}(F:Frame p k d)(K D a R ρ u:ℝ)(z:Fin n→V p):Prop:=
  markFrac (fun i=>flag K (z i))<u ∧
  ∀m:V p,‖m‖≤D → ∀t∈band a R,‖kept F K z t m‖<ρ

/-- Inheritance of the population gap by a genuine normalized component of
the centered empirical row law and of its next common-index resample.
It is sufficient for only a small tail of population mass to be outside
the fixed ball. No tail condition is imposed on the variables beyond that
cutoff. One good event works for all data-dependent centers in the ball. -/
theorem two_generation_component {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {p k d:ℕ}(F:Frame p k d)(Y:Ω→V p)(ym:Measurable Y)
    (K D b ρ e:ℝ)(K0:0≤K)(ep:0<e)(e3:3*e<1)
    (tail:∫y,flag K (Y y) ∂μ≤e):
    ∃C L:ℝ,1≤C ∧ 0<L ∧ ∀(n:ℕ)[NeZero n](R:ℝ),0≤R →
      (∀t∈band b R,‖∫y,phase F t (Y y) ∂μ‖≤ρ) →
      ∃E:Set (Fin n→Ω), (Measure.pi (fun _:Fin n=>μ)).real E≤budget n k L R e ∧
      ∀x:Fin n→Ω,x∉E →
      goodSample F K D (C*b) (R/C) (ρ+9*e) (2*e) (fun i=>Y (x i)) ∧
      ∃E':Set (Fin n→Fin n),(Measure.pi (fun _:Fin n=>indexLaw n)).real E'≤budget n k L R e ∧
      ∀σ:Fin n→Fin n,σ∉E' →
        goodSample F K D (C*b) (R/C) (ρ+14*e) (3*e) (fun i=>Y (x (σ i))):=by
  have e1:e≤1:=by linarith
  let f:=fun y=>win K (Y y)
  let M:=fun y=>flag K (Y y)
  have mm:Measurable M:=(flag_meas K).comp ym
  have mn(y):0≤M y:=by unfold M flag;split <;>norm_num
  have mp(y):M y≤1:=by unfold M flag;split <;>norm_num
  have bound(y):‖f y‖≤K:=by unfold f win;split <;>simp_all
  obtain ⟨C,L,C1,Lp,outer⟩:=centered_two_level μ F f ((win_meas K).comp ym)
    K D b (ρ+2*e) e bound ep e1
  refine ⟨C,L,C1,Lp,?_⟩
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
#print axioms SelfNormalized.TrueBoundedComponent.two_generation_component
