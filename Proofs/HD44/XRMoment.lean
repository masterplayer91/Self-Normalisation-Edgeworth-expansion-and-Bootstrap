import HD44.XRAll
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


variable {A : ℝ}

theorem pay (mn : 0 ≤ M) (mom : Sixth (P : Measure (Vec p)) M)
    (ha : (∑ j, ‖a j‖) ≤ 1) (hb : (∑ s, ‖b s‖) ≤ 1)
    (cn : 0 ≤ C) (kn : 0 ≤ K)
    {f : Vec p → ℝ} (fn : ∀ x, 0 ≤ f x) (bd : ∀ x, f x ≤ C*K*rootBound M a b x ^ 6) :
    (∫ x, f x ∂(P:Measure (Vec p))) ≤ momentCost M * C * K := by
  obtain ⟨ci,cw⟩ := rootBound_moment mn mom ha hb
  refine (integral_mono_of_nonneg (ae_of_all _ fn) (ci.const_mul (C*K)) (ae_of_all _ bd)).trans ?_
  rw [integral_const_mul]
  have r : rowCost M ^ 6 ≤ momentCost M :=
    le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 27)
  exact (mul_le_mul_of_nonneg_left (cw.trans r) (by positivity : 0 ≤ C*K)).trans_eq (by ring)

theorem mark_moment (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P : Measure (Vec p)) M)
    (an : 0 ≤ A) (a0 : ∑ i, ‖a i‖ ≤ A) (bn : 0 ≤ B) (b0 : ∑ j, ‖b j‖ ≤ B) :
    let W := fun x => ∑ s,b s*(centeredSlot P n s x:ℂ)
    (∀ x, ‖W x‖ ≤ 2*B/Dsize n p) ∧
    (∫ x, ‖raw n a x‖*‖W x‖ ∂(P : Measure (Vec p))) ≤ momentCost M*A*B*mu n p^3 ∧
    (∫ x, ‖W x‖^2 ∂(P : Measure (Vec p))) ≤ momentCost M*B^2*mu n p^4 ∧
    (∫ x, ‖W x‖^3 ∂(P : Measure (Vec p))) ≤ momentCost M*B^3*mu n p^6 := by
  intro W
  have mp := mu_pos (n:=n) (p:=p)
  obtain ⟨α,ah,ae⟩ := coefficient_units an a0
  obtain ⟨β,bh,be⟩ := coefficient_units bn b0
  have u (x : Vec p) : ‖raw n a x‖ ≤ A*(mu n p * rootBound M α β x) := by
    rw [raw_scale ae,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg an]
    exact mul_le_mul_of_nonneg_left (normalized_raw n mn mom ah bh x).1 an
  have v (x : Vec p) : ‖W x‖ ≤ B*(mu n p * rootBound M α β x)^2 := by
    change ‖allMark P n b x‖ ≤ _
    rw [allMark_scale be,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bn]
    exact mul_le_mul_of_nonneg_left (normalized_all n mn mom ah bh x) bn
  refine ⟨allMark_cap P n b0,?_,?_,?_⟩
  · rw [mul_assoc (momentCost M) A B]
    refine pay mn mom ah bh (by positivity) (by positivity) (fun _ => by positivity) (fun x => ?_)
    refine (mul_le_mul (u x) (v x) (norm_nonneg _) ((norm_nonneg _).trans (u x))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (rootBound_one mn α β x) (by decide : 3 ≤ 6)) (by positivity : 0 ≤ A*B*mu n p^3))
    exact le_of_eq (by ring)
  · refine pay mn mom ah bh (by positivity) (by positivity) (fun _ => by positivity) (fun x => ?_)
    refine (pow_le_pow_left₀ (norm_nonneg _) (v x) 2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (rootBound_one mn α β x) (by decide : 4 ≤ 6)) (by positivity : 0 ≤ B^2*mu n p^4))
    exact le_of_eq (by ring)
  · refine pay mn mom ah bh (by positivity) (by positivity) (fun _ => by positivity) (fun x => ?_)
    exact (pow_le_pow_left₀ (norm_nonneg _) (v x) 3).trans_eq (by ring)

end HD44.Six.Counts.SparseRank.Pop
