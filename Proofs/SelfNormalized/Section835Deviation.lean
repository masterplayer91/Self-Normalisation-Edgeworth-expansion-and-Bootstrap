import SelfNormalized.Section835Grid
import SelfNormalized.Section835Transfer
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ}

theorem exp_grid [NeZero n] [NeZero p] :
    (((n^2*p^2:ℕ):ℝ)+1)*(2*exp (-9*logSize n p)) ≤ 4/((n:ℝ)*p^2) := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have po : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have e : exp (-9*logSize n p) ≤ 1/((n:ℝ)^4*p^4) := by
    rw [one_div,←Real.exp_log (show 0 < (n:ℝ)^4*p^4 by positivity),←exp_neg,
        exp_le_exp,log_mul (by positivity) (by positivity),log_pow,log_pow]
    unfold logSize
    push_cast
    linarith only [log_natCast_nonneg n,log_natCast_nonneg p]
  push_cast
  have le : 1 ≤ (n:ℝ)^2*p^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ no) (one_le_pow₀ po)
  refine (mul_le_mul (show (n:ℝ)^2*p^2+1 ≤ 2*((n:ℝ)^2*p^2) by linarith)
    (mul_le_mul_of_nonneg_left e (by norm_num)) (by positivity) (by positivity)).trans ?_
  rw [one_div,←div_eq_mul_inv,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right no (show 0 ≤ (n:ℝ)^3*p^4 by positivity)]

def misses (f : Ω → ℝ) (M D : ℝ) : Set (Fin n → Ω) :=
  {x | 100*D*(1+n*M+∑ i,f (x i)^2) < (∑ i,f (x i))^2}

theorem miss_price [NeZero n] [NeZero p] (P : ProbabilityMeasure Ω) (f : Ω → ℝ)
    (fm : Measurable f) (fi : Integrable f (P:Measure Ω))
    (sq : Integrable (fun z => f z ^ 2) (P:Measure Ω))
    (zero : (∫ z,f z ∂(P:Measure Ω)) = 0)
    (cap : (∫ z,f z ^ 2 ∂(P:Measure Ω)) ≤ M) (mn : 0 ≤ M) :
    (Base.sample P n).real (misses f M (logSize n p)) ≤ (4+M)/((n:ℝ)*p^2) := by
  let S := Base.sample P n
  let h := fun z => f z ^ 2
  let T := empirical (n:=n) h
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨i,a⟩ := iid_average (n:=n) (P:=P) (fm.pow_const 2) sq
  have nn (x) : 0 ≤ T x := by unfold T empirical h;positivity
  have b := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall nn)
    i ((n:ℝ)*p^2)).trans (a.le.trans cap)
  have price : S.real {x | (n:ℝ)*p^2 ≤ T x} ≤ M/((n:ℝ)*p^2) :=
    (le_div_iff₀' (by positivity)).mpr b
  have u : misses (n:=n) f M (logSize n p) ⊆
      scoreBad f M (logSize n p) (n^2*p^2) ∪ {x | (n:ℝ)*p^2 ≤ T x} := by
    intro x hx
    by_cases v : (∑ i,f (x i)^2) ≤ ((n^2*p^2:ℕ):ℝ)
    · exact Or.inl ⟨v,hx⟩
    apply Or.inr
    change (n:ℝ)*p^2 ≤ (∑ i,f (x i)^2)/n
    push_cast at v
    exact (le_div_iff₀ np).mpr (by linarith only [v])
  have pos := zero_lt_one.trans_le (logSize_ge_one n p)
  refine (measureReal_mono u).trans ((measureReal_union_le ..).trans ?_)
  rw [add_div]
  exact add_le_add ((scoreBad_prob P f fm fi sq zero cap mn pos _).trans exp_grid) price
#print axioms miss_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
