import SmallFittedCaps
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments EmpiricalOrdinary EmpiricalEndpoint OrdinaryCLT EmpiricalTube TrueBoundedComponent EmpiricalTwoBands EmpiricalRankEvents PolynomialBandShift EmpiricalFrequency EmpiricalCube

theorem small_joint_fit_windows {p k:ℕ}[NeZero p](F:Frame p k 4){D b ρ A:ℝ}
    (dp:0<D)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ap:0<A):
    ∃c u t v L C₁ C₂:ℝ,0<c ∧ 0≤u ∧ u<1 ∧ 0<t ∧ 0≤v ∧ v<1 ∧ 0<L ∧ 0<C₁ ∧ 0<C₂ ∧
    ∀(n:ℕ)[NeZero n](P:RowLaw p){M:ℝ},0≤M → standardRows P → momentBound P 6 M →
      (∀ᵐ y ∂(P:Measure (Vec p)), ‖y‖≤D*sqrt n) → liftGap P 4 b ρ →
      let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
      ∃ Z:Set (Rows n p),μ.real Z≤C₁*(1+M)/(n:ℝ)^2 ∧
        Integrable (rowSixth (n:=n) (p:=p)) μ ∧ (∫x,rowSixth x ∂μ)≤4096*p*M ∧
        ∀x∉Z,fitDomain D x ∧
          let Q:=standardizedFitted x (varianceScale x)
          standardRows Q ∧ momentBound Q 6 (rowSixth x) ∧ localBand F Q c (L*maxFreq n p) u ∧
          ∃Y:Set (Rows n p),(Measure.pi (fun _:Fin n=>(Q:Measure (Vec p)))).real Y≤ C₂*(1+rowSixth x)/(n:ℝ)^2 ∧
          ∀y∉Y, fitDomain (4*D) y ∧
             localBand F (standardizedFitted y (varianceScale y)) t (A*maxFreq n p) v := by
  obtain ⟨c,u,t,v,L,E,H,cp,up,ul,tp,vp,vl,lp,e₀,h₀,win⟩:=prepivot_two_quartic_windows F bp r0 r1 ap
  obtain ⟨D₁,s₁,first⟩:=bounded_sixth_fit (p:=p) dp
  obtain ⟨D₂,s₂,second⟩:=bounded_sixth_fit (p:=p) (D:=4*D) (by positivity)
  refine ⟨c,u,t,v,L,E+D₁,H+D₂,cp,up,ul,tp,vp,vl,lp,by positivity,by positivity,?_⟩
  intro n _ P M mp st mom supp gap μ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  obtain ⟨Z,z,ws⟩:=win n P st gap
  let bad(D:ℝ):Set (Rows n p):={x|¬fitDomain D x}
  have main:=first n P mp st mom supp
  have price:=rowSixth_integral (n:=n) P mom
  refine ⟨Z∪bad D,(measureReal_union_le ..).trans ((add_le_add z main).trans ?_),price.1,price.2,?_⟩
  · rw [←add_div];apply div_le_div_of_nonneg_right _ (by positivity);nlinarith only [mul_nonneg e₀.le mp]
  intro x safe
  have good:fitDomain D x:=Classical.byContradiction (fun g=>safe (Or.inr g))
  obtain ⟨a,⟨Y,y,iv⟩⟩:=ws x (fun z=>safe (Or.inl z)) good.1
  obtain ⟨ss,sm,sr⟩:=next_sixth_coordinates dp x good
  let Q:=standardizedFitted x (varianceScale x)
  have rp:0≤rowSixth x:=by unfold rowSixth;positivity
  have trial:=second n Q rp ss sm (small_fitted_cap dp.le x good)
  refine ⟨good,ss,sm,a,Y∪bad (4*D),(measureReal_union_le ..).trans ((add_le_add y trial).trans ?_),?_⟩
  · rw [←add_div];apply div_le_div_of_nonneg_right _ (by positivity);nlinarith only [mul_nonneg h₀.le rp]
  intro w hw
  have gw:fitDomain (4*D) w:=Classical.byContradiction (fun g=>hw (Or.inr g))
  exact ⟨gw,iv w (fun h=>hw (Or.inl h)) gw.1⟩
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.small_joint_fit_windows
