import SelfNormalized.Section833Jensen
import SelfNormalized.Section833Average
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


open Base
variable {P : ProbabilityMeasure α} {L v : α → ℝ} {A a : ℝ}
variable {F : Forms ι α} {m : (Fin n → α) → α}

theorem from_fourth (t : Projection μ L M) [IsProbabilityMeasure μ]
    (i : Integrable L μ) (e : (∫ x, L x ∂μ) = 0) :
    HasScore μ L (1+M) := by
  have g (x) : L x^2 ≤ 1+L x^4 := by nlinarith only [sq_nonneg (1-L x^2)]
  have h : Integrable (fun x => 1 + L x^4) μ := (integrable_const _).add t.int
  have u : Integrable (fun x => L x^2) μ := by
    refine h.mono' (t.meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact g x
  refine ⟨t.meas,i,e,u,(integral_mono u h g).trans ?_⟩
  rw [integral_add (integrable_const _) t.int,integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add le_rfl t.bound

structure Centered (F : Forms ι α) (μ : Measure α) : Prop where
  x : ∀ j, Integrable (F.x j) μ ∧ (∫ v, F.x j v ∂μ) = 0
  y : ∀ j, Integrable (F.y j) μ ∧ (∫ v, F.y j v ∂μ) = 0
  z : ∀ j, Integrable (F.z j) μ ∧ (∫ v, F.z j v ∂μ) = 0

theorem gram_width [NeZero n] (mp : MeanMap F L m) (mh : F.Marginal (P:Measure α) M)
    (h : Centered F (P:Measure α)) (mn : 0 ≤ M)
    (vm : Measurable v) (v₂ : Integrable (fun x => v x^2) (P : Measure α))
    (vb : (∫ x, v x^2 ∂(P : Measure α)) ≤ 1)
    (cap : ∀ x, |a*v x| ≤ A) :
    let Q := rowTilt P (fun x => a*v x) (measurable_const.mul vm) cap
    Integrable (fun x => F.meanCost (m x)) (sample Q n) ∧
    (∫ x, F.meanCost (m x) ∂sample Q n) ≤ 3 * secondPrice n (1+M) A a := by
  intro Q
  let ν := sample Q n
  let b := secondPrice n (1+M) A a
  have bn : 0 ≤ b := price_nn _ (by positivity) _ _
  have lhs (f : α → ℝ) (fm : Measurable f) (fi : Integrable (fun x => f x^4) (P:Measure α))
      (fb : (∫ x,f x^4 ∂(P:Measure α)) ≤ M)
      (sc : Integrable f (P:Measure α) ∧ (∫ x, f x ∂(P:Measure α)) = 0)
      (eq : ∀ x, f (m x) = empirical f x) :
      Integrable (fun x => f (m x)^2) ν ∧ (∫ x, f (m x)^2 ∂ν) ≤ b := by
    simp_rw [eq]
    exact tilted_feature (n:=n) (from_fourth ⟨fm,fi,fb⟩ sc.1 sc.2) vm v₂ vb cap
  have sx (j) := lhs _ (mh.mx j) (mh.ix j) (mh.bx j) (h.x j) (mp.fx j)
  have sy (j) := lhs _ (mh.my j) (mh.iy j) (mh.by₀ j) (h.y j) (mp.fy j)
  have sz (j) := lhs _ (mh.mz j) (mh.iz j) (mh.bz j) (h.z j) (mp.fz j)
  let c (j : ι) (x : Fin n → α) :=
    |F.b j| * (F.x j (m x)^2+F.y j (m x)^2+F.z j (m x)^2)
  have xy (j) : Integrable (fun x => F.x j (m x)^2 + F.y j (m x)^2) ν :=
    (sx j).1.add (sy j).1
  have ci (j) : Integrable (c j) ν := ((xy j).add (sz j).1).const_mul _
  have eb (j) : (∫ x, c j x ∂ν) ≤ |F.b j| * (3*b) := by
    unfold c
    rw [integral_const_mul,integral_add (xy j) (sz j).1,integral_add (sx j).1 (sy j).1]
    exact mul_le_mul_of_nonneg_left (by linarith only [(sx j).2,(sy j).2,(sz j).2]) (abs_nonneg _)
  refine ⟨integrable_finset_sum _ (fun j _ => ci j),?_⟩
  change (∫ x, ∑ j, c j x ∂ν) ≤ 3*b
  rw [integral_finset_sum _ (fun j _ => ci j)]
  refine (sum_le_sum (fun j _ => eb j)).trans ?_
  rw [←sum_mul]
  exact mul_le_of_le_one_left (by positivity) F.bm
#print axioms gram_width

end OrdinaryWildThreeHalves.Calibration
