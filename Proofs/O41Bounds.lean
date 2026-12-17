import O41Basic
noncomputable section
open Real MeasureTheory Set Finset
namespace WildOrthantGeometry
variable {k : ℕ}

-- OrdinaryWildThreeHalves.lean, lines 196 to 196
abbrev Vec (k : ℕ) := Fin k → ℝ

-- OrdinaryWildThreeHalves.lean, lines 334 to 334
def bil (H : Fin k → Fin k → ℝ) (x y : Vec k) := ∑ i, ∑ j, x i*(H i j*y j)
end WildOrthantGeometry
end
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (bil)

-- OrdinaryWildThreeHalves.lean, lines 1754 to 1755
def exceed {Ω : Type*} {p : ℕ} (X : Ω → Vec p) (J : Finset (Fin p)) (s : ℝ) : Set Ω :=
  {ω | ∀ j ∈ J, s < X ω j}

-- OrdinaryWildThreeHalves.lean, lines 1797 to 1823
theorem weighted_intersections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p : ℕ} (X : Ω → Vec p)
    (xm : ∀ j, Measurable (fun x => X x j)) (s b : ℝ) :
    (∑ J : Finset (Fin p), b^J.card * μ.real (exceed X J s)) =
      ∫ x, (1+b)^((univ.filter (fun j => s<X x j)).card) ∂μ := by
  classical
  let A := fun J => exceed X J s
  have measurableA (J : Finset (Fin p)) : MeasurableSet (A J) := by
    simp only [A,exceed,Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (xm j)
  let f := fun (J : Finset (Fin p)) => (A J).indicator (fun _ => b^J.card)
  have fi (J : Finset (Fin p)) : Integrable (f J) μ :=
    (integrable_const _).indicator (measurableA J)
  have integ (J : Finset (Fin p)) : ∫ x, f J x ∂μ = b^J.card*μ.real (A J) := by
    simpa [f,smul_eq_mul,mul_comm] using
      (integral_indicator_const (μ:=μ) (b^J.card) (measurableA J))
  have point (x : Ω) : (∑ J, f J x) = (1+b)^((univ.filter (fun j => s<X x j)).card) := by
    let B := univ.filter (fun j => s<X x j)
    have hit (J : Finset (Fin p)) : x ∈ A J ↔ J ⊆ B := by simp [A,exceed,B,Finset.subset_iff]
    have filterEq : univ.filter (fun J : Finset (Fin p) => J ⊆ B) = B.powerset := by ext; simp
    simp only [f,Set.indicator,hit,←Finset.sum_filter,filterEq]
    simpa [B] using (Finset.prod_one_add (f:=fun _ : Fin p => b) B).symm
  calc
    _ = ∑ J, ∫ x, f J x ∂μ := by simp_rw [integ]; rfl
    _ = ∫ x, ∑ J, f J x ∂μ := (integral_finset_sum _ (fun J _ => fi J)).symm
    _ = _ := integral_congr_ae (ae_of_all _ point)

-- OrdinaryWildThreeHalves.lean, lines 4631 to 4632
def blockPopulation {k p:ℕ} (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j=>∫x,x (J i)*x (J j) ∂(P:Measure (Vec p))

-- OrdinaryWildThreeHalves.lean, lines 4779 to 4803
private theorem population_pair_integrable {p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (i j:Fin p) :
    Integrable (fun x=>x i*x j) (P:Measure (Vec p)) := by
  have sqI (l:Fin p) : Integrable (fun x:Vec p=>(x l)^2) (P:Measure (Vec p)) := by
    by_contra hn; have h:=(data.1 l).2.1; rw [integral_undef hn] at h; norm_num at h
  have cap := ((sqI i).add (sqI j)).div_const 2
  apply cap.mono' ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
  filter_upwards with x; rw [Real.norm_eq_abs,abs_mul]
  change |x i| * |x j| ≤ ((x i)^2+(x j)^2)/2
  nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]

theorem block_population_form {k p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (J:Fin k→Fin p) (v:Vec k) :
    bil (blockPopulation P J) v v=(∫x,(∑i,v i*x (J i))^2 ∂(P:Measure (Vec p))) := by
  let f := fun i j (x:Vec p) => (v i*v j)*(x (J i)*x (J j))
  have fi(i j): Integrable (f i j) (P:Measure (Vec p)) := (population_pair_integrable P data (J i) (J j)).const_mul _
  have ii(i) : Integrable (fun x=>∑j,f i j x) (P:Measure (Vec p)) := integrable_finset_sum _ (fun j _=>fi i j)
  have id(x:Vec p) : (∑i,v i*x (J i))^2=∑i,∑j,f i j x := by
    rw [sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]
    apply sum_congr rfl; intro j _; dsimp only [f]; ring
  simp_rw [id]
  rw [integral_finset_sum univ (fun i _=>ii i)]
  simp_rw [integral_finset_sum univ (fun j _=>fi _ j)]
  simp only [f,integral_const_mul,bil,blockPopulation]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
end OrdinaryWildThreeHalves
end
