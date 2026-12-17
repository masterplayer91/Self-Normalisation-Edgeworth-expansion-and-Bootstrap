import SelfNormalized.Section825RunIntegrate
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

/-- One power beyond the dimension in each variable leaves an integrable tail. -/
def planeTail (p r : ℕ) := Fintype.card (degreeSlots p r) + 1

/-- We allow growth of order k in the numerator frequencies. The other
twelve powers cover the cost of the fourth interpolation layer. -/
def firstOrder (p k : ℕ) := k + 12 + planeTail p 1
def scatterOrder (p : ℕ) := 12 + planeTail p 2

def planeKernel (z : RankPlane p) : ℝ :=
  ((1+‖z.1‖)^planeTail p 1)⁻¹ * ((1+‖z.2‖)^planeTail p 2)⁻¹

theorem planeKernel_nn (z : RankPlane p) : 0 ≤ planeKernel z := by
  unfold planeKernel
  positivity

theorem planeKernel_integrable (p : ℕ) :
    Integrable (planeKernel (p:=p)) volume := by
  have h (r : ℕ) : Integrable (fun x : degreeSlots p r → ℝ =>
      ((1+‖x‖)^planeTail p r)⁻¹) volume := by
    have lt : (Module.finrank ℝ (degreeSlots p r → ℝ) : ℝ) < (planeTail p r : ℝ) := by
      rw [Module.finrank_pi]
      unfold planeTail
      norm_num
    have i := integrable_one_add_norm (μ:=volume) lt
    refine i.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact (h 1).mul_prod (h 2)

def planeCost (p : ℕ) : ℝ :=
  (1 + (Fintype.card (degreeSlots p 1) : ℝ) + Fintype.card (degreeSlots p 2))^12

theorem planeCost_nn (p : ℕ) : 0 ≤ planeCost p := by
  unfold planeCost
  positivity

theorem freqAmp_plane (z : RankPlane p) :
    freqAmp z^12 ≤ planeCost p * (1+‖z.1‖)^12 * (1+‖z.2‖)^12 := by
  have s (r : ℕ) (x : degreeSlots p r → ℝ) :
      ∑ j, |x j| ≤ (Fintype.card (degreeSlots p r) : ℝ) * ‖x‖ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => |x j|) ‖x‖
      (fun j _ => by simpa using norm_le_pi_norm x j)
  unfold planeCost
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (zero_le_one.trans (freqAmp_ge z)) ?_ _
  unfold freqAmp
  refine (add_le_add (add_le_add le_rfl (s 1 z.1)) (s 2 z.2)).trans ?_
  let B := (1+‖z.1‖)*(1+‖z.2‖)
  have l : 1+‖z.1‖ ≤ B :=
    le_mul_of_one_le_right (by positivity) (by simp)
  have r : 1+‖z.2‖ ≤ B :=
    le_mul_of_one_le_left (by positivity) (by simp)
  rw [mul_assoc, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add ((le_add_of_nonneg_right (norm_nonneg _)).trans l)
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans l) (by positivity)))
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans r) (by positivity))

theorem first_damped (ap : 0 < a) (j : ℕ) (z : RankPlane p) :
    (1+‖z.1‖)^j * exp (-a*firstEnergy z) ≤ expCost a j * exp (2*a) := by
  let E := firstEnergy z
  have nn : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have le : ‖z.1‖ ≤ 1+E := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have s : z.1 i ^ 2 ≤ E := Finset.single_le_sum
      (f:=fun j => z.1 j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (z.1 i), sq_nonneg (|z.1 i| - 1)]
  have fp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h := (div_le_iff₀ fp).mp (Real.pow_div_factorial_le_exp (a*(2+E)) (by positivity) j)
  rw [mul_pow] at h
  have t : (2+E)^j ≤ expCost a j * exp (a*(2+E)) := by
    rw [expCost, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z.1‖) (by linarith : 1+‖z.1‖ ≤ 2+E) j).trans t)
    (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  unfold E
  ring_nf

#print axioms planeKernel_integrable
#print axioms first_damped

end SelfNormalized.TwoRunBounds
end
