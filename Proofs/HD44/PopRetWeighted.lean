import HD44.PopRetGap
import HD44.EmpiricalStrips
import HD44.DirectionScale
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

def weighted {ι : Type} [Fintype ι] (s : ι → ℝ) (a : ι → Index p → ℝ) (e : Index p) :=
  ∑ j,s j*a j e

theorem weighted_mass {ι : Type} [Fintype ι] (s : ι → ℝ) (a : ι → Index p → ℝ)
    (h : ∀ i, mass n (a i) ≤ A) :
    mass n (weighted s a) ≤ (∑ j,|s j|)*A := by
  have cp := cut_pos (n:=n) (p:=p)
  calc
    _ ≤ ∑ e ∈ liftIndices p 4,(∑ j, |s j*a j e|)*cutoff n p ^deg e := by
      apply sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ j,|s j| * mass n (a j) := by
      simp only [sum_mul,abs_mul,mass,mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))

theorem weighted_eval {ι : Type} [Fintype ι] (s : ι → ℝ) (a : ι → Index p → ℝ) (x : Vec p) :
    poly (weighted s a) x = ∑ j,s j*poly (a j) x := by
  simp only [poly,weighted,sum_mul]
  rw [sum_comm]
  simp only [mul_sum,mul_assoc]

theorem l1 (hz : On z I) (un : ∑ j,z j^2 = 1) :
    (∑ j,|z j|) ≤ √(I.card:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [un,mul_one] using dir_l1_general hz

def gradW (n : ℕ) (f : Cubic p) (v : Fin f.count → ℝ) (i : Fin f.count) :=
  f.w i * 3 * (v i)^2 / √(Dsize n p)
def gradA (n : ℕ) (f : Cubic p) (v : Fin f.count → ℝ) :=
  weighted (gradW n f v) f.a

theorem grad_bound {f : Cubic p} {v : Fin f.count → ℝ}
    (ad : f.Normalized n P A) (base : ∀ i, |v i| ≤ B) :
    (∀ j,gradA n f v (single j) = 0) ∧
    mass n (gradA n f v) ≤ 3*A^2*B^2/√(Dsize n p) := by
  have dx := size_lb (n:=n) (p:=p)
  have xp := Real.sqrt_pos.mpr (zero_lt_one.trans_le dx)
  have an := zero_le_one.trans ad.one
  constructor
  · intro j
    unfold gradA weighted
    apply sum_eq_zero
    intro i _
    obtain ⟨ax⟩ := ad.axes i
    rw [ax.eq,ax.low _ (by rw [degree_single];decide),zero_mul,mul_zero]
  have h (i) : mass n (f.a i) ≤ A := by
    obtain ⟨ax⟩ := ad.axes i
    have cp := cut_pos (n:=n) (p:=p)
    have m : 0 ≤ mass n (f.a i) := sum_nonneg fun _ _ => by positivity
    exact (le_mul_of_one_le_left m dx).trans (Cubic.atom_mass ax)
  have v (i) : |gradW n f v i| ≤ |f.w i| * (3 * B^2 / √(Dsize n p)) := by
    rw [gradW,abs_div,abs_mul,abs_mul,abs_of_pos xp,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_nonneg (sq_nonneg (v i)),←mul_div_assoc,←mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (base i) 2) (by positivity)) xp.le
  have k := sum_le_sum (s:=univ) (fun i _ => v i)
  rw [←sum_mul] at k
  have l := k.trans (mul_le_mul_of_nonneg_right ad.total (by positivity))
  exact (weighted_mass _ _ h).trans ((mul_le_mul_of_nonneg_right l an).trans_eq (by ring))

end Osc.Retain
end HD44.Six
