import HD44.MixedJet
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

def signVec (I : Finset (Fin p)) (σ : I → Bool) : Vec p :=
  fun j => if hj : j ∈ I then if σ ⟨j,hj⟩ then 1 else -1 else 0

theorem signVec_abs (I : Finset (Fin p)) (σ : I → Bool) :
    ∀ j ∈ I, |signVec I σ j| = 1 := by
  intro j hj
  unfold signVec;rw [dif_pos hj];split <;> simp

theorem orthant_le (F : Mat p) (q : ℝ) (I : Finset (Fin p)) (σ : I → Bool) :
    (freq p).real (orthant F q I (signVec I σ)) ≤ joint (table F q) I := by
  rw [joint_eq]
  change (freq p).real _ ≤ (freq p).real {x | ∀ j ∈ I,q < |F.mulVec x j|}
  refine measureReal_mono ?_
  intro x hx j hj
  have h := (hx j hj).trans_le (le_abs_self _)
  rwa [abs_mul,signVec_abs I σ j hj,one_mul] at h

theorem power_charge (m : ℕ) (ni : I.Nonempty) (nn : 0 ≤ R) :
    √((I.card:ℝ)*R)^m ≤ m.factorial * (exp 1)^I.card * √R^m := by
  have ci : 1 ≤ (I.card:ℝ) := by exact_mod_cast ni.card_pos
  rw [Real.sqrt_mul (Nat.cast_nonneg _),mul_pow]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (sqrt_nonneg _)
    (show √(I.card:ℝ) ≤ (I.card:ℝ) by
      rw [Real.sqrt_le_iff];constructor <;> nlinarith) m).trans ?_) (by positivity)
  rw [←exp_nat_mul,mul_one,mul_comm,←div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))]
  exact pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _

def charge (m : ℕ) (T κ B : ℝ) := mixedCost m (massCost T κ) B * m.factorial

theorem derivative_charge (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T)
    (ni : I.Nonempty) (σ : I → Bool) (bn : 0 ≤ B) (s : Safe B us) (len : us.length = m) :
    |mixed (translate (orthant F q I (signVec I σ))) us 0| ≤
    charge m T κ B * √(Dsize n p)^m * (exp 1)^I.card * joint (table F q) I := by
  have dp : 0 ≤ Dsize n p := zero_le_one.trans size_lb
  refine (mixed_orthant law.std law.spec kp fac loc _ (signVec_abs I σ) ni s).trans ?_
  rw [len]
  have z := cost_nn bn m (massCost T κ)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (power_charge m ni dp) z)
    (orthant_le F q I σ) measureReal_nonneg (by positivity)).trans_eq ?_
  unfold charge;ring

/-- Each intersection and sign may select its own derivative directions.
The charge is uniform in dimension for fixed derivative order. -/
theorem signed_sum (kp : 0 < κ) (kp' : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (bn : 0 ≤ B) (zn : 0 ≤ Z)
    (dirs : ∀ I : Finset (Fin p), (I → Bool) → List (Vec p))
    (s : ∀ I σ, Safe B (dirs I σ))
    (len : ∀ I σ, (dirs I σ).length = m) :
    (∑ I : Finset (Fin p) with I.Nonempty,
      ∑ σ : I → Bool, Z^I.card * |mixed (translate (orthant F q I (signVec I σ))) (dirs I σ) 0|) ≤
    charge m T κ B * √(Dsize n p)^m * price K T (2 * Z * exp 1) := by
  let A := charge m T κ B * √(Dsize n p)^m
  have an : 0 ≤ A := by
    have := cost_nn bn m (massCost T κ)
    unfold A charge;positivity
  let v := 2*Z*exp 1
  have vn : 0 ≤ v := by unfold v;positivity
  have z := mul_le_mul_of_nonneg_left (generating_bound kp' law fac loc le_rfl vn) an
  refine le_trans ?_ z
  rw [←cover_sum, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun I : Finset (Fin p) => I.Nonempty) univ)
    (fun I _ _ => mul_nonneg an (cover_nn (table_nn _ _) vn I)))
  apply sum_le_sum
  intro I hi
  have ne := (mem_filter.mp hi).2
  have u := sum_le_sum (s:=(univ : Finset (I → Bool))) fun σ _ =>
    mul_le_mul_of_nonneg_left (derivative_charge kp law fac loc ne σ bn (s I σ) (len I σ))
      (pow_nonneg zn I.card)
  refine u.trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,nsmul_eq_mul]
  simp only [v,A,cover,mul_pow,Nat.cast_pow,Nat.cast_ofNat]
  ring

end Counts
end HD44.Six
