import HD44.StripBand
import HD44.Deficit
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

abbrev Index (p : ℕ) := Fin p → Fin 5
def deg (e : Index p) := ∑ j,(e j : ℕ)
def supp (e : Index p) := univ.filter (fun j => 0 < (e j : ℕ))
def mono (e : Index p) (x : Vec p) := ∏ j,x j^(e j:ℕ)
def clip (n : ℕ) (x : Vec p) : Vec p := fun j => core (cutoff n p) (x j)

def poly (a : Index p → ℝ) (x : Vec p) := ∑ e ∈ liftIndices p 4, a e * mono e x
def err (n : ℕ) (e : Index p) (x : Vec p) :=
  (cutoff n p)^deg e * (widthScale n p * ∑ j ∈ supp e,x j ^6)

theorem mono_meas (e : Index p) : Measurable (mono e) := by unfold mono; fun_prop
theorem clip_meas : Measurable (clip n (p:=p)) :=
  measurable_pi_lambda _ (fun j => (core_meas _).comp (measurable_pi_apply j))
theorem poly_meas (a : Index p → ℝ) : Measurable (poly a) := by
  unfold poly; exact Finset.measurable_sum _ fun e _ => measurable_const.mul (mono_meas e)

theorem supp_le {e : Index p} (he : e ∈ liftIndices p 4) : (supp e).card ≤ 4 := by
  have h : (supp e).card ≤ ∑ j ∈ supp e,(e j:ℕ) := by
    simpa using sum_le_sum (s:=supp e) (fun j hj =>
      (show 1 ≤ (e j:ℕ) from (mem_filter.mp hj).2))
  exact h.trans ((sum_le_sum_of_subset (subset_univ _)).trans (mem_filter.mp he).2.2)

theorem mono_loss (n : ℕ) [NeZero n] (x : Vec p) {e : Index p}
    (he : e ∈ liftIndices p 4) : |mono e x - mono e (clip n x)| ≤ err n e x := by
  have bp := cut_pos (n:=n) (p:=p)
  by_cases h : ∀ j ∈ supp e, |x j| ≤ cutoff n p
  · have a : mono e x = mono e (clip n x) := by
      apply prod_congr rfl
      intro j _
      by_cases u : 0 < (e j:ℕ)
      · simp [clip,core,not_lt.mpr (h j (mem_filter.mpr ⟨mem_univ _,u⟩))]
      · simp [Nat.eq_zero_of_not_pos u]
    rw [a,sub_self,abs_zero]
    unfold err widthScale; positivity
  push_neg at h
  obtain ⟨j,hj,hu⟩ := h
  have a : mono e (clip n x) = 0 := by
    apply prod_eq_zero (mem_univ j)
    simp [clip,core,hu,zero_pow (show (e j : ℕ) ≠ 0 from (mem_filter.mp hj).2.ne')]
  obtain ⟨k,hk,hm⟩ := exists_max_image (supp e) (fun l => |x l|) ⟨j,hj⟩
  have t : cutoff n p ≤ |x k| := hu.le.trans (hm j hj)
  rw [a,sub_zero]
  have v : |mono e x| ≤ |x k| ^ deg e := by
    rw [mono,Finset.abs_prod,deg,← Finset.prod_pow_eq_pow_sum]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_pow]
    by_cases u : 0 < (e i:ℕ)
    · exact pow_le_pow_left₀ (abs_nonneg _) (hm i (mem_filter.mpr ⟨mem_univ i,u⟩)) _
    · simp [Nat.eq_zero_of_not_pos u]
  apply v.trans
  have s : x k ^ 6 ≤ ∑ i ∈ supp e,x i ^6 :=
    single_le_sum (f:=fun i => x i ^6) (by intros; positivity) hk
  have de : deg e ≤ 6 := (show deg e ≤ 4 from (mem_filter.mp he).2.2).trans (by decide)
  have g := pow_le_pow_right₀ ((one_le_div bp).mpr t) de
  rw [div_pow,div_pow,Even.pow_abs (by decide : Even 6)] at g
  rw [err,←cut_scale]
  rw [div_le_iff₀ (by positivity : 0 < (cutoff n p)^deg e)] at g
  rw [mul_comm,←div_eq_inv_mul]
  exact g.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right s (by positivity))
    (by positivity))
end Osc
end HD44.Six
