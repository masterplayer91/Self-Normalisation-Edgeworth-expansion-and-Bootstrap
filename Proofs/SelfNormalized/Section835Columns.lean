import SelfNormalized.Section834Selective
import SelfNormalized.Section835Scalar
import SelfNormalized.Section835Location
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ} {x y : Rows n p} {L : ℝ}

def fitExponent (C A B : ℝ) := skewCost C A (energyConst B)+1
def fitMultiplier (C L A B : ℝ) := tailConst C L (skewCost C A (energyConst B))

def fittedSafe (x y : Rows n p) (j : Fin p) (D r B : ℝ) :=
    goodFourth (fun i => x i j) (fun i => centered y i j)
      (lightRows r x j) D r (energyConst B)

/-- Uniform for either fit, including negative lower trial thresholds.
The original sample determines the capped fee even after refitting. -/
theorem one_column [NeZero p]
    (m : ScalarMills (sample ν n) δ C) (dp : 0 < δ) (cn : 0 ≤ C)
    (cb : CentralBound p t D L A) (rn : 0 ≤ r) (rs : r ≤ 1) (sz : n*r ≤ 1)
    (large : A^2*(2*energyConst B) ≤ δ^4*D)
    (j : Fin p) (g : fittedSafe x y j D r B) :
    (sample ν n).real {w | t < component (draw y w) j} ≤
      fitMultiplier C L A B*(1/(p:ℝ))*exp (fitExponent C A B * countFee r x j) := by
  let E := skewCost C A (energyConst B)
  have an := cb.scale
  have el : 1 ≤ E := by unfold E skewCost energyConst; exact le_add_of_nonneg_right (by positivity)
  have kp : 0 < E+1 := by linarith
  have ln := cb.coeff
  have pos : 0 ≤ tailConst C L E := by unfold tailConst;positivity
  have hi := large_price cb cn el
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht] at hi
    apply local_tail x y ν j rn ht pos kp.le hi
    exact fun sm => mills_short m dp cn cb ht (by unfold energyConst;positivity) rn rs sz
      large g (count_light rn x j) sm
  · rw [max_eq_right (le_of_not_ge ht)] at hi
    have nn : 0 ≤ countFee r x j := sum_nonneg fun _ _ => le_min zero_le_one (by positivity)
    apply le_trans measureReal_le_one
    apply hi.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg pos (by positivity))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simpa using nn) kp.le)

theorem positive_exponent (an : 0 ≤ A) : 0 < fitExponent C A B := by
  unfold fitExponent skewCost energyConst;positivity

theorem positive_multiplier (cn : 0 ≤ C) (ln : 0 ≤ L) : 0 ≤ fitMultiplier C L A B := by
  unfold fitMultiplier tailConst;positivity

theorem sum_columns [NeZero p] {J : Finset (Fin p)} {τ R : ℝ} {ω : Fin p → ℝ}
    (m : ScalarMills (sample ν n) δ C) (dp : 0 < δ) (cn : 0 ≤ C)
    (cb : CentralBound p t D L A) (rn : 0 ≤ r) (rs : r ≤ 1) (sz : n*r ≤ 1)
    (large : A^2*(2*energyConst B) ≤ δ^4*D)
    (rp : 0 ≤ R) (tp : 0 < τ) (tu : τ ≤ 1) (ow : ∀ j, (1:ℝ)/p ≤ ω j)
    (fail : ∀ j ∈ Jᶜ, τ ≤ r*∑ i, (x i j)^4)
    (safe : ∀ j ∈ Jᶜ, fittedSafe x y j D r B) :
    (∑ j ∈ Jᶜ, (sample ν n).real {w | t < component (draw y w) j}) ≤
      (fitMultiplier C L A B*(1+1/(fitExponent C A B*τ))) *
        bill R (fitExponent C A B) r ω x :=
  discarded_sum x y ν t (positive_exponent cb.scale) rn rp (positive_multiplier cn cb.coeff)
    tp tu ow fail (fun j hj => one_column m dp cn cb rn rs sz large j (safe j hj))

#print axioms sum_columns
end OrdinaryWildThreeHalves.Calibration.Endpoints
