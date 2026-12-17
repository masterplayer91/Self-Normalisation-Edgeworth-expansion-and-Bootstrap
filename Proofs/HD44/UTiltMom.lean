import HD44.UTiltPrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}


open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log log_dim_room small_order scale_sq)


theorem tilt_load_bound (mom : Sixth (P:Measure (Vec p)) M) (I : Finset (Fin p)) :
    Integrable (tiltLoad I) (P : Measure (Vec p)) ∧
    (∫ x, tiltLoad I x ∂(P : Measure (Vec p))) ≤ I.card * (1+|M|) := by
  have u (j : Fin p) (_ : j ∈ I) : Integrable (fun x => 1+x j^6) (P:Measure (Vec p)) :=
    (integrable_const _).add (mom.int6 j)
  unfold tiltLoad
  refine ⟨integrable_finset_sum _ u,?_⟩
  rw [integral_finset_sum _ u]
  calc
    _ ≤ ∑ _j ∈ I, (1+|M|) := by
      apply sum_le_sum;intro j _
      rw [integral_add (integrable_const _) (mom.int6 j),integral_const]
      simpa using (mom.mom6 j).trans (le_abs_self M)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem raw_score_first (law : Laws P M κ K b ρ) (n : ℕ) (θ : Vec p) :
    Integrable (rawScore n θ) (P : Measure (Vec p)) ∧
    (∫ x, rawScore n θ x ∂(P : Measure (Vec p))) = 0 := by
  have t (i : Fin p) : Integrable (fun x => x i) (P:Measure (Vec p)) := by
    refine ((integrable_const (1:ℝ)).add (pair_int law.mom i i)).mono'
      (measurable_pi_apply i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖x i‖ ≤ 1 + x i*x i
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x i| - 1),sq_abs (x i)]
  have u (j : Fin p) (_ : j ∈ univ) :
      Integrable (fun x => θ j*x j) (P:Measure (Vec p)) := (t j).const_mul _
  unfold rawScore
  refine ⟨(integrable_finset_sum _ u).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ u]
  simp [integral_const_mul,fun j => (law.std j).1]

theorem raw_score_second (law : Laws P M κ K b ρ)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) :
    Integrable (fun x => rawScore n θ x ^ 2) (P : Measure (Vec p)) ∧
    (∫ x, rawScore n θ x ^ 2 ∂(P : Measure (Vec p))) ≤
      |K| * |L| * (I.card*Dsize n p) / n := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have eq (x : Vec p) : rawScore n θ x ^ 2 =
      (∑ i,∑ j, θ i*(x i*x j)*θ j) / n := by
    rw [rawScore,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),pow_two,sum_mul]
    apply congrArg (fun a : ℝ => a / n)
    apply sum_congr rfl;intro i _
    rw [mul_sum]
    apply sum_congr rfl;intro j _
    ring
  have u (i j : Fin p) (_ : j ∈ univ) :
      Integrable (fun x => θ i*(x i*x j)*θ j) (P:Measure (Vec p)) :=
    ((pair_int law.mom i j).const_mul _).mul_const _
  have v (i : Fin p) (_ : i ∈ univ) :
      Integrable (fun x => ∑ j,θ i*(x i*x j)*θ j) (P:Measure (Vec p)) :=
    integrable_finset_sum _ (u i)
  simp_rw [eq]
  refine ⟨(integrable_finset_sum _ v).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ v]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  simp_rw [fun i => integral_finset_sum _ (u i),integral_mul_const,integral_const_mul]
  rw [mul_assoc]
  refine (law.spec θ).2.trans ?_
  exact mul_le_mul (le_abs_self _) (tp.trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (by positivity))) (by positivity) (by positivity)

end Osc.Retain
end HD44.Six
