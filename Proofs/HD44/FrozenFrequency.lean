import HD44.FrozenMGF
import HD44.ScaleTransform
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

open Window
variable {Y : Rows n p → Rows n p} {F : Faces n p}

open GaussianPair
def exponent (q T s : ℝ) (j : Fin p) (Y : Rows n p → Rows n p) (x : Rows n p) :=
  q*(signed s j (Y x) - q) + (T+3)

def excess (P : RowLaw p) (q T s : ℝ) (F : Faces n p) (j : Fin p)
    (Y : Rows n p → Rows n p) :=
  ∫ z in (Set.Icc (-1:ℝ) 1)ᶜ, Window.kernel
    ((sample P n).tilted (exponent q T s j Y)) (offset 1 s F j Y) (goalRate n p/q) z

theorem cost_scaled (P : RowLaw p) (qp : 0 < q) (my : Measurable Y)
    (mf : ∀ j,Measurable (F j)) (s T : ℝ) (j : Fin p) :
    integralCost P q T s F j Y ≤
      (∫ x, tilt q T s j Y x ∂sample P n) *
        (q⁻¹ * (2*dens0 + excess P q T s F j Y)) := by
  have i : Integrable (fun x => exp (exponent q T s j Y x)) (sample P n) :=
    (tilt_bound my q T s j).int _
  haveI : IsProbabilityMeasure ((sample P n).tilted (exponent q T s j Y)) :=
    isProbabilityMeasure_tilted i
  have e := rescale i (offset 1 s F j Y) qp (goalRate n p)
  have a : (fun x => q * offset 1 s F j Y x) = offset q s F j Y := by
    ext; simp [offset]
  rw [a] at e
  unfold integralCost
  refine e.trans_le ?_
  have m := integral_split (μ:=(sample P n).tilted (exponent q T s j Y))
    (offset_m (q:=1) (s:=s) (j:=j) my mf) (div_pos (goal_pos (n:=n) (p:=p)) qp)
    1 zero_le_one
  rw [mul_one] at m
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left m (by positivity)) (integral_exp_pos i).le

theorem full_cost (loc : Location n p q T) (std : standardRows P)
    (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M) (mf : ∀ j,Measurable (F j))
    (i k : Fin n) (y : Vec p × Vec p) (sig : |s| = 1)
    (zp : 0 ≤ A) (z : excess P q T s F j (frozen i k y) ≤ A) :
    integralCost P q T s F j (frozen i k y) ≤
      (T*priceTilt M T*(2*dens0+A))/p := by
  have b := cost_scaled P loc.sp (frozen_meas i k y) mf s T j
  have t := frozen_mgf loc sig std mom mn j i k y
  have a := dens0_pos
  have qp := loc.sp
  have m : 0 ≤ ∫ x,tilt q T s j (frozen i k y) x ∂sample P n :=
    integral_nonneg (fun _ => (exp_pos _).le)
  have d := b.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (2*dens0)) z) (by positivity)) m)
  refine (d.trans (mul_le_mul_of_nonneg_right t (by positivity))).trans ?_
  have pr : 0 < priceTilt M T := exp_pos _
  have u := mul_le_mul_of_nonneg_right loc.price
    (show 0 ≤ priceTilt M T * (2*dens0+A) by positivity)
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos p : 0 < (p:ℝ))]
  rw [div_eq_mul_inv] at u
  linarith only [u]

/-- No factor p or q appears in the residual Fourier estimate. -/
def Residual (P : RowLaw p) (q T A : ℝ) (F : Faces n p) :=
  ∀ (j : Fin p) (i k : Fin n), i ≠ k → ∀ y s, s = 1 ∨ s = -1 →
    excess P q T s F j (frozen i k y) ≤ A

theorem stripped (loc : Location n p q T) (std : standardRows P)
    (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M) (mf : ∀ j,Measurable (F j))
    (zp : 0 ≤ A) (money : 8*(T*priceTilt M T*(2*dens0+A)) ≤ L)
    (res : Residual P q T A F) :
    FourierStrips P q T L F := by
  intro j i k ik y s hs
  have v := res j i k ik y s hs
  have t : |s| = 1 := by rcases hs with rfl|rfl <;> norm_num
  apply (full_cost loc std mom mn mf i k y t zp v).trans
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right money (Nat.cast_nonneg p)]

end Correction
end HD44.Six
