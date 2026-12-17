import MixR28Taylor
/-! Compute and match the exact quadratic polynomial for a signed row.
Horizontal pairs contribute the covariance. Vertical increments have
common mean one in each coordinate. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

def basis (i : Fin p) : Vec p := fun j => if i=j then 1 else 0

theorem hv_expand (x : Vec p) : horiz x = ∑ i, x i • horiz (basis i) := by
  ext j <;> simp [horiz, basis, Prod.fst_sum, Prod.snd_sum, sum_apply, mul_ite]

theorem vv_expand (x : Vec p) : vert x = ∑ i, x i • vert (basis i) := by
  ext j <;> simp [vert, basis, Prod.fst_sum, Prod.snd_sum, sum_apply, mul_ite]

theorem dir_hv (F : State p → ℝ) (u : State p) (x : Vec p) :
    dir F (horiz x) u = ∑ i, x i * dir F (horiz (basis i)) u := by
  simp only [dir,hv_expand x,map_sum,map_smul,smul_eq_mul]

theorem dir_vv (F : State p → ℝ) (u : State p) (x : Vec p) :
    dir F (vert x) u = ∑ i, x i * dir F (vert (basis i)) u := by
  simp only [dir,vv_expand x,map_sum,map_smul,smul_eq_mul]

theorem dir_hh (reg : Reg (k+2) C F) (u : State p) (x : Vec p) :
    dir (dir F (horiz x)) (horiz x) u =
      ∑ i, ∑ j, x i*x j * dir (dir F (horiz (basis i))) (horiz (basis j)) u := by
  have eq : dir F (horiz x) = fun y => ∑ i, x i * dir F (horiz (basis i)) y :=
    funext fun y => dir_hv F y x
  have der := HasFDerivAt.sum (u:=univ) (A:=fun i y => x i * dir F (horiz (basis i)) y)
    (fun i _ => (((reg.next (horiz (basis i))).diff u).hasFDerivAt.const_mul (x i)))
  rw [eq,dir,der.fderiv,ContinuousLinearMap.sum_apply]
  apply sum_congr rfl; intro i _
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul]
  change x i * dir (dir F (horiz (basis i))) (horiz x) u = _
  rw [dir_hv _ u x,mul_sum]
  apply sum_congr rfl; intro j _; ring

theorem coord_int (P : RowLaw p) (mom : momentBound P 3 M) (i : Fin p) :
    Integrable (fun x => x i) (P : Measure (Vec p)) := by
  refine Curve.coeff_integrable (r:=1) (zero_le_one : (0:ℝ) ≤ 1) P mom
    (by norm_num) _ (measurable_pi_apply i) ?_
  intro x
  rw [pow_one,one_mul]
  exact (norm_le_pi_norm x i).trans (le_max_right ..)

theorem pair_int (P : RowLaw p) (mom : momentBound P 3 M) (i j : Fin p) :
    Integrable (fun x => x i * x j) (P : Measure (Vec p)) := by
  refine Curve.coeff_integrable (r:=2) (zero_le_one : (0:ℝ) ≤ 1) P mom
    (by norm_num) _ ((measurable_pi_apply i).mul (measurable_pi_apply j)) ?_
  intro x
  rw [one_mul,abs_mul,pow_two]
  exact mul_le_mul ((norm_le_pi_norm x i).trans (le_max_right ..))
    ((norm_le_pi_norm x j).trans (le_max_right ..)) (abs_nonneg _) (size_pos _).le

def expected (F : State p → ℝ) (u : State p) (h : ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :=
  F u + h^2 * (∑ i, dir F (vert (basis i)) u) +
    h^2/2 * ∑ i, ∑ j, R i j * dir (dir F (horiz (basis i))) (horiz (basis j)) u

theorem poly_mean (reg : Reg (k+2) C F) (P : RowLaw p) (std : standardRows P)
    (mom : momentBound P 3 M) (u : State p) (h : ℝ) (w : Vec p → Vec p)
    (wi : ∀ i, Integrable (fun x => w x i) (P : Measure (Vec p)))
    (we : ∀ i, (∫ x, w x i ∂(P : Measure (Vec p))) = 1) :
    let f := fun x => poly F u h (horiz x) (vert (w x))
    Integrable f (P : Measure (Vec p)) ∧
    (∫ x, f x ∂(P : Measure (Vec p))) = expected F u h (correl P) := by
  intro f
  let μ := (P : Measure (Vec p))
  let a := fun i => dir F (horiz (basis i)) u
  let b := fun i => dir F (vert (basis i)) u
  let c := fun i j => dir (dir F (horiz (basis i))) (horiz (basis j)) u
  let A := fun x : Vec p => ∑ i, x i * a i
  let B := fun x : Vec p => ∑ i, w x i * b i
  let D := fun x : Vec p => ∑ i, ∑ j, x i*x j * c i j
  have e : f = fun x => F u + h*A x + h^2*B x + h^2/2*D x := by
    funext x
    dsimp only [f,poly]
    rw [dir_hh reg, dir_hv F u x, dir_vv]
  have ai : Integrable A μ := integrable_finset_sum _ (fun i _ => (coord_int P mom i).mul_const (a i))
  have bi : Integrable B μ := integrable_finset_sum _ (fun i _ => (wi i).mul_const (b i))
  have dj (i : Fin p) : Integrable (fun x => ∑ j, x i*x j * c i j) μ :=
    integrable_finset_sum _ (fun j _ => (pair_int P mom i j).mul_const (c i j))
  have di : Integrable D μ := integrable_finset_sum _ (fun i _ => dj i)
  have ma : (∫ x, A x ∂μ) = 0 := by
    unfold A
    rw [integral_finset_sum _ (fun i _ => (coord_int P mom i).mul_const (a i))]
    apply sum_eq_zero; intro i _
    rw [integral_mul_const, (std i).1,zero_mul]
  have mb : (∫ x, B x ∂μ) = ∑ i, b i := by
    unfold B
    rw [integral_finset_sum _ (fun i _ => (wi i).mul_const (b i))]
    apply sum_congr rfl; intro i _
    rw [integral_mul_const,we i,one_mul]
  have md : (∫ x, D x ∂μ) = ∑ i, ∑ j, correl P i j * c i j := by
    unfold D
    rw [integral_finset_sum _ (fun i _ => dj i)]
    apply sum_congr rfl; intro i _
    rw [integral_finset_sum _ (fun j _ => (pair_int P mom i j).mul_const (c i j))]
    apply sum_congr rfl; intro j _
    rw [integral_mul_const]
    rfl
  rw [e]
  have i₁ : Integrable (fun x => F u + h*A x) μ := (integrable_const (μ:=μ) (F u)).add (ai.const_mul h)
  have i₂ : Integrable (fun x => F u + h*A x + h^2*B x) μ := i₁.add (bi.const_mul (h^2))
  refine ⟨i₂.add (di.const_mul _),?_⟩
  dsimp only
  rw [integral_add i₂ (di.const_mul _),integral_add i₁ (bi.const_mul _),
    integral_add (integrable_const _) (ai.const_mul _), integral_const, measureReal_univ_eq_one,
    one_smul,integral_const_mul,integral_const_mul,integral_const_mul,ma,mb,md,mul_zero,add_zero]
  rfl

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.poly_mean
