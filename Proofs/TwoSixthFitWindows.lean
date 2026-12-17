import SixthFitCoordinates
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments EmpiricalOrdinary EmpiricalEndpoint OrdinaryCLT EmpiricalTube TrueBoundedComponent EmpiricalTwoBands EmpiricalRankEvents PolynomialBandShift EmpiricalFrequency EmpiricalCube

/-- The actual discrete law obtained by centering and standardizing a regular array. -/
theorem next_sixth_coordinates {p n:ℕ}[NeZero n]{D:ℝ}(dp:0<D)(x:Rows n p)(good:fitDomain D x):
    let Q:=standardizedFitted x (varianceScale x)
    standardRows Q ∧ momentBound Q 6 (rowSixth x) ∧
    (∀ᵐ y ∂(Q:Measure (Vec p)), ‖y‖≤ (2*(D+1))*sqrt n) := by
  intro Q
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sr:1≤sqrt (n:ℝ):=by simpa using sqrt_le_sqrt np
  constructor
  · apply standardizedFitted_std
    intro j;by_contra! h
    have eq:varianceScale x j=0:=by simp [varianceScale,sqrt_eq_zero_of_nonpos h]
    have b:=(good.1.2 j).1;rw [eq] at b;norm_num at b
  constructor
  · have u (j):|varianceScale x j|≤2:=by rw [abs_of_nonneg (by dsimp [varianceScale];positivity)];exact (good.1.2 j).2
    simpa only [rowSixth,show 64*(2:ℝ)^6=4096 by norm_num] using standardFitted_sixth x _ (show 0≤(2:ℝ) by norm_num) u
  · change ∀ᵐ y ∂(indexLaw n).map (cubeRows x), ‖y‖≤_
    apply (ae_map_iff (measurable_of_finite _).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
    apply ae_of_all _;intro k
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    have id : centered x k j=x k j-fittedMean x j:=by dsimp [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
    have h:|x k j-fittedMean x j|≤D*sqrt n+1:=by
      exact (abs_sub ..).trans (add_le_add ((abs_coord _ _).trans (good.2 k)) ((abs_coord _ _).trans good.1.1))
    have ds:|varianceScale x j|≤2:=by rw [abs_of_nonneg (by dsimp [varianceScale];positivity)];exact (good.1.2 j).2
    change |varianceScale x j * centered x k j|≤_
    rw [abs_mul,id]
    exact (mul_le_mul ds h (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem sixth_joint_fit_windows {p k:ℕ}[NeZero p](F:Frame p k 4){D b ρ A:ℝ}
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
          ∀y∉Y, fitDomain (2*(D+1)) y ∧
             localBand F (standardizedFitted y (varianceScale y)) t (A*maxFreq n p) v := by
  obtain ⟨c,u,t,v,L,E,H,cp,up,ul,tp,vp,vl,lp,e₀,h₀,win⟩:=prepivot_two_quartic_windows F bp r0 r1 ap
  obtain ⟨D₁,s₁,first⟩:=bounded_sixth_fit (p:=p) dp
  obtain ⟨D₂,s₂,second⟩:=bounded_sixth_fit (p:=p) (D:=2*(D+1)) (by positivity)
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
  have trial:=second n Q rp ss sm sr
  refine ⟨good,ss,sm,a,Y∪bad (2*(D+1)),(measureReal_union_le ..).trans ((add_le_add y trial).trans ?_),?_⟩
  · rw [←add_div];apply div_le_div_of_nonneg_right _ (by positivity);nlinarith only [mul_nonneg h₀.le rp]
  intro w hw
  have gw:fitDomain (2*(D+1)) w:=Classical.byContradiction (fun g=>hw (Or.inr g))
  exact ⟨gw,iv w (fun h=>hw (Or.inl h)) gw.1⟩
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.next_sixth_coordinates
#print axioms SelfNormalized.EmpiricalReservoir.sixth_joint_fit_windows
