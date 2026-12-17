import SelfNormalized.Section832Mean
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

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Random sets and signed approximations may depend on the original
sample. The positive dominating weights and the schedule are fixed. -/
theorem integrated [IsProbabilityMeasure μ] (hw : ∀ J, 0 ≤ w J) (an : 0 ≤ a)
    (hu : Monotone u) (un : ∀ k, 0 ≤ u k)
    (budget : ∀ k : ℕ, (k:ℝ) * u (k+1) ≤ C*b^k)
    (rn : 0 ≤ R) {d : Ω → ι → ℝ} (dn : ∀ x j, 0 ≤ d x j)
    (di : ∀ j, Integrable (fun x => d x j) μ) (db : ∀ j, (∫ x, d x j ∂μ) ≤ R)
    (ν : Measure Ξ) [IsFiniteMeasure ν] (m : ℕ) (mp : 1≤m)
    (X : Ω → Ξ → Finset ι) (S : Ω → Finset ι) (F : Ω → Finset ι → ℝ)
    (xm : ∀ x B, MeasurableSet (X x ⁻¹' {B}))
    (gf : ∀ x, ∀ J ⊆ S x, |F x J| ≤ cover w a J)
    (one : ∀ x, ∀ J ⊆ S x, J.card=1 → ¬admissible u (d x) J →
      ν.real {y | J ⊆ X x y} ≤ cover w a J)
    (test : ∀ x, ∀ J ⊆ S x, J.card≤m → admissible u (d x) J →
      |ν.real {y | J ⊆ X x y} - F x J| ≤ toll u (d x) (cover w a) J) :
    ∃ Q : Ω → ℝ, Integrable Q μ ∧ (∀ x, 0 ≤ Q x) ∧
      (∫ x, Q x ∂μ) ≤ (1/2:ℝ)^m * generating w (2*a) +
        8 * (C * generating w (b*a) * R) ∧
      ∀ x, |ν.real {y | (S x ∩ X x y).card = 0} - partialSum (F x) (S x) m| ≤ Q x := by
  let v := (1/2:ℝ)^m * generating w (2*a)
  obtain ⟨i,h⟩ := linear_mean hw an un budget rn di db
  refine ⟨fun x => v + 8*linearMass u (cover w a) d x,
    (integrable_const v).add (i.const_mul 8),?_,?_,?_⟩
  · intro x
    exact (abs_nonneg _).trans (law_bound ν (X x) (xm x) hu un (dn x) hw an
      (gf x) (one x) m mp (test x))
  · rw [integral_add (integrable_const _) (i.const_mul 8), integral_const,
      measureReal_univ_eq_one,one_smul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8))
  exact fun x => law_bound ν (X x) (xm x) hu un (dn x) hw an (gf x) (one x) m mp (test x)

def schedule (L : ℝ) (r k : ℕ) := L*(1+(k:ℝ))^r

theorem schedule_mono {L : ℝ} (ln : 0 ≤ L) (r : ℕ) : Monotone (schedule L r) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h)) r) ln

theorem schedule_budget {L : ℝ} (ln : 0 ≤ L) (r k : ℕ) :
    (k:ℝ)*schedule L r (k+1) ≤ (L*2^r)*(2*2^r)^k := by
  have p : (k:ℝ)+1 ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Nat.cast_succ]; linarith only [ih,Nat.cast_nonneg (α:=ℝ) k]
  have z : 1+((k+1:ℕ):ℝ)≤2*2^k := by rw [Nat.cast_succ];linarith only [p,Nat.cast_nonneg (α:=ℝ) k]
  unfold schedule
  refine (mul_le_mul (show (k:ℝ)≤2^k by linarith only [p])
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z r) ln)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k r]
  ring
#print axioms integrated
#print axioms schedule_budget

end OrdinaryWildThreeHalves.AdaptiveSieve
