import SelfNormalized.Section832Law
open MeasureTheory
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {u : ℕ → ℝ} {G : Finset ι → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ} {a b C M D R : ℝ}

def linearMass (u : ℕ → ℝ) (G : Finset ι → ℝ) (d : Ω → ι → ℝ) (x : Ω) :=
  ∑ j, coeff u G j * d x j

theorem linear_mean (hw : ∀ J, 0 ≤ w J) (an : 0 ≤ a) (un : ∀ k, 0 ≤ u k)
    (budget : ∀ k : ℕ, (k:ℝ) * u (k+1) ≤ C*b^k)
    (rn : 0 ≤ R) {d : Ω → ι → ℝ}
    (di : ∀ j, Integrable (fun x => d x j) μ) (db : ∀ j, (∫ x, d x j ∂μ) ≤ R) :
    Integrable (linearMass u (cover w a) d) μ ∧
    (∫ x, linearMass u (cover w a) d x ∂μ) ≤ C*generating w (b*a)*R := by
  have ii (j) : Integrable (fun x => coeff u (cover w a) j * d x j) μ := (di j).const_mul _
  refine ⟨integrable_finset_sum _ (fun j _ => ii j), ?_⟩
  unfold linearMass
  rw [integral_finset_sum _ (fun j _ => ii j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coeff_total hw an budget) rn)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (db j) (coeff_nn un (cover_nn hw an) j)

def fourth (D : ℝ) (X : Ω → Fin n → ι → ℝ) (x : Ω) (j : ι) :=
  (D^3/(n:ℝ)^2) * ∑ i, (X x i j)^4

theorem fourth_nn (dn : 0 ≤ D) (X : Ω → Fin n → ι → ℝ) (x : Ω) (j : ι) :
    0 ≤ fourth D X x j := by unfold fourth;positivity

theorem fourth_mean [NeZero n] (dn : 0 ≤ D) (X : Ω → Fin n → ι → ℝ)
    (xi : ∀ i j, Integrable (fun x => (X x i j)^4) μ)
    (xm : ∀ i j, (∫ x, (X x i j)^4 ∂μ) ≤ M) (j : ι) :
    Integrable (fun x => fourth D X x j) μ ∧
    (∫ x, fourth D X x j ∂μ) ≤ M*(D^3/n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine ⟨(integrable_finset_sum _ (fun i _ => xi i j)).const_mul _, ?_⟩
  unfold fourth
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => xi i j)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => xm i j)
    (show 0 ≤ D^3/(n:ℝ)^2 by positivity)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  <;> ring

/-- Integrated bound for the genuine fourth-moment marks. Arbitrary
dependence among all entries is permitted. -/
theorem fourth_total [NeZero n] (hw : ∀ J, 0 ≤ w J) (an : 0 ≤ a) (un : ∀ k, 0 ≤ u k)
    (budget : ∀ k : ℕ, (k:ℝ) * u (k+1) ≤ C*b^k)
    (dn : 0 ≤ D) (mn : 0 ≤ M) (X : Ω → Fin n → ι → ℝ)
    (xi : ∀ i j, Integrable (fun x => (X x i j)^4) μ)
    (xm : ∀ i j, (∫ x, (X x i j)^4 ∂μ) ≤ M) :
    Integrable (linearMass u (cover w a) (fourth D X)) μ ∧
      (∫ x, linearMass u (cover w a) (fourth D X) x ∂μ)
        ≤ C*generating w (b*a)*(M*(D^3/n)) :=
  linear_mean hw an un budget (by positivity)
    (fun j => (fourth_mean dn X xi xm j).1) (fun j => (fourth_mean dn X xi xm j).2)

#print axioms fourth_total

end OrdinaryWildThreeHalves.AdaptiveSieve
