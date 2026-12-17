import HD44.CubicBill
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

variable {l : Fin n}

theorem mu_identity (n p : ℕ) [NeZero n] [NeZero p] :
    mu n p ^ 2 / √(Dsize n p) = mu n p / √(n:ℝ) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [mu,sqrt_div dp.le]
  field_simp
  linarith only [congrArg (fun v : ℝ => v*n) (Real.sq_sqrt dp.le)]

theorem reserve_bound (cn : 0 ≤ C) (h : u ≤ 2/(n:ℝ)^8) :
    u * (C * (n:ℝ)^3) ≤ 2*C * mu n p ^ 2 := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have nz := zero_lt_one.trans_le np
  have e : 1 ≤ (n:ℝ)^5 * mu n p ^2 := (size_lb (n:=n) (p:=p)).trans
    ((mu_sq (n:=n) (p:=p)).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ np (by decide)) (sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C*(n:ℝ)^3)).trans ?_
  calc
    _ = 2*C/(n:ℝ)^5 := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)];linarith only [mul_le_mul_of_nonneg_left e cn]

include sc loc ss std mom in
theorem weighted (i k l : Fin n) (z : Vec p × Vec p) :
    let ν := indRows (tiltedRows P loc ss j i k z)
    Integrable (d.invoice n B T j l) ν ∧
    (∫ x,d.invoice n B T j l x ∂ν) ≤ price B T * mu n p / √(n:ℝ) := by
  let ν := indRows (tiltedRows P loc ss j i k z)
  have a := ((((weight_bd n j T).mul (price_bd sc)).comp (measurable_pi_apply l)).int ν).const_mul
    (regularCost B T)
  have e := d.exceptional_m n B T
  have f := (integrable_const (μ:=ν) (reserveCost B T*(n:ℝ)^3)).indicator e
  refine ⟨(a.add f).div_const _,?_⟩
  unfold invoice
  rw [integral_div,integral_add a f,integral_const_mul,integral_indicator e,
    setIntegral_const,smul_eq_mul]
  rw [mul_div_assoc,←mu_identity,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have b := mul_le_mul_of_nonneg_left (product_pay sc loc ss std mom i k l z)
    (show 0 ≤ regularCost B T by unfold regularCost;positivity)
  have c := reserve_bound (p:=p) (show 0 ≤ reserveCost B T by unfold reserveCost;positivity)
    (exception_cost sc loc ss std mom i k z)
  unfold price
  linarith only [b,c,sq_nonneg (mu n p)]

include sc loc ss std mom in
theorem cubic_low (i k : Fin n) (z : Vec p × Vec p) :
    Influence (indRows (tiltedRows P loc ss j i k z)) j T (price B T)
      (fun x => d.face (frozen i k z x)) := by
  intro l
  let ν := indRows (tiltedRows P loc ss j i k z)
  let a := sensitive j T (fun x => d.face (frozen i k z x)) l
  have u : ∀ x, 0 ≤ a x := by intro x;unfold a sensitive lowWeight ampRow;positivity
  have m : Measurable a := by
    have p := d.face_m.comp (frozen_meas i k z)
    exact ((weight_bd n j T).m.comp (measurable_pi_apply l)).mul
      (p.sub (p.comp ((Wild45.setAt_meas l).comp (measurable_id.prodMk measurable_const)))).abs
  have g : ∀ x, a x ≤ d.invoice n B T j l x :=
    fun x => sensitive_bound sc (zero_le_one.trans loc.Ap) x i k l z
  obtain ⟨ai,c⟩ := weighted sc loc ss std mom i k l z
  have v : Integrable a ν := ai.mono' m.aestronglyMeasurable (ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (u x)];exact g x))
  exact ⟨v,(integral_mono v ai g).trans c⟩

end Cubic
end Osc
end HD44.Six
