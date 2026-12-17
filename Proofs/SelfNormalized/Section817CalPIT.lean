import SelfNormalized.Section817CalRank
import SelfNormalized.Section816SignedW4
import SelfNormalized.Section816InnerExceptional

open Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1800000
variable {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {a b t η : ℝ}

def nonflat (x : Rows n p) : Prop := ∀ j : Fin p, ∃ i : Fin n, dev x i j ≠ 0

theorem fitted_no_atom (ac : (ν : Measure ℝ) ≪ volume)
    (ok : nonflat x) (t : ℝ) :
    ∀ᵐ w ∂sample ν n, score (resample x w) ≠ t := by
  have cols : ∀ᵐ w ∂sample ν n, ∀ j, |column (resample x w) j| ≠ |t| := by
    rw [ae_all_iff]
    intro j
    obtain ⟨i,h⟩ := ok j
    exact SelfNormalized.WildCube.Observed.Calibration.column_atom ac x j i h |t|
  filter_upwards [cols] with w hw
  obtain ⟨j,_,eqn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (column (resample x w))
  intro ht
  exact hw j (congrArg abs (eqn.symm.trans ht))

theorem leftFit_eq (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x) (t : ℝ) :
    leftFit ν x t = fitCDF ν x t := by
  apply measureReal_congr
  filter_upwards [fitted_no_atom ν x ac ok t] with w hw
  exact propext ⟨fun lt => le_of_lt lt, fun le => lt_of_le_of_ne le hw⟩

theorem fitted_q_hit (bu : b ≤ 1) :
    b ≤ fitCDF ν x (quantile (fitCDF ν x) b) := by
  by_contra! lt
  have m : Measurable (fun w : Vec n => resample x w) := by unfold resample; fun_prop
  obtain ⟨c,ch,cl⟩ := rank_right (sample ν n)
    (fun w => score (resample x w)) (score_measurable.comp m) lt
  have H : c ≤ quantile (fitCDF ν x) b := by
    refine le_csInf (fitted_nonempty ν x bu) (fun d hd => ?_)
    exact le_of_not_gt (fun l => (not_le_of_gt cl) (hd.trans (fitCDF_mono ν x l.le)))
  exact (not_le_of_gt ch) H

theorem fitted_q_eq (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x)
    (bp : 0 < b) (bu : b ≤ 1) : fitCDF ν x (quantile (fitCDF ν x) b) = b := by
  refine le_antisymm ?_ (fitted_q_hit ν x bu)
  rw [← leftFit_eq ν x ac ok]
  exact accept_rank ν x bp le_rfl

def frozenRank (w : Vec n) := fitCDF ν x (score (resample x w))

theorem frozenRank_meas : Measurable (frozenRank ν x) := by
  have m : Measurable (fun w : Vec n => resample x w) := by unfold resample; fun_prop
  exact (fitCDF_mono ν x).measurable.comp (score_measurable.comp m)

theorem frozen_uniform (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x)
    (bp : 0 < b) (bu : b ≤ 1) :
    (sample ν n).real {w | frozenRank ν x w < b} = b := by
  have eqn : {w | frozenRank ν x w < b} =
      {w | score (resample x w) < quantile (fitCDF ν x) b} := by
    ext w; simp only [mem_setOf_eq, frozenRank]
    constructor
    · exact fun lt => lt_of_not_ge fun le =>
        (not_le_of_gt lt) ((fitted_q_hit ν x bu).trans (fitCDF_mono ν x le))
    · exact fun lt => lt_of_not_ge fun le =>
        (not_le_of_gt lt) (csInf_le (fitted_bddBelow ν x bp) le)
  rw [eqn]
  exact (leftFit_eq ν x ac ok _).trans (fitted_q_eq ν x ac ok bp bu)


theorem frozen_uniform_le (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x)
    (bp : 0 ≤ b) (bu : b ≤ 1) :
    (sample ν n).real {w | frozenRank ν x w ≤ b} = b := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨c,hc,ch⟩ := exists_between h
    have p := measureReal_mono (μ:=sample ν n)
      (s₁:={w | frozenRank ν x w ≤ b}) (s₂:={w | frozenRank ν x w < c})
      (fun w h' => lt_of_le_of_lt h' hc)
    rw [frozen_uniform ν x ac ok (bp.trans_lt hc) (ch.le.trans measureReal_le_one)] at p
    exact (not_le_of_gt ch) p
  · rcases bp.eq_or_lt with z | pos
    · rw [← z]; exact measureReal_nonneg
    · exact (frozen_uniform ν x ac ok pos bu).symm.le.trans
        (measureReal_mono (fun w hw => (show frozenRank ν x w < b from hw).le))

omit [NeZero p] in
theorem nonflat_outside [NeZero n] {M H κ K : ℝ} (P : ProbabilityMeasure (Vec p))
    (ho : 1 ≤ H) (loss : M/H^2 ≤ 1/8) (data : dataClass P M κ K)
    (ok : x ∉ Tail.dataBad P H) : nonflat x := by
  intro j
  by_contra! all
  let m := (∑ i, x i j) / n
  have z : ∀ i, x i j - m = 0 := all
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have pos : 0 < (n:ℝ) / 2 * (1 + m ^ 2) := by positivity
  have cut := centerGram_good P j ho loss data x (fun h => ok (mem_iUnion.mpr ⟨j,h⟩)) m
  simp only [z, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero] at cut
  exact (not_le_of_gt pos) cut

theorem nonflat_price [NeZero n] {M H κ K : ℝ} (P : ProbabilityMeasure (Vec p))
    (ho : 1 ≤ H) (loss : M/H^2 ≤ 1/8) (data : dataClass P M κ K) :
    (sample P n).real {x | ¬ nonflat x} ≤
      (8192 * (H^2)^2 + 6) * rateR n p := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have Hp : 0 < H := by linarith
  have rn : 0 ≤ rateR n p := (show 0 ≤ rate2 n p by unfold rate2; positivity).trans
    (rate2_le_rateR n p)
  by_cases hs : 8192 * (H^2)^2 * logSize n p ≤ (n:ℝ)
  · have hg : -(n:ℝ) * (1/8:ℝ)^2 / (16 * (H^2)^2) ≤ -(8 * logSize n p) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h₁ : (sample P n).real {x | ¬ nonflat x} ≤ (sample P n).real (Tail.dataBad P H) :=
      measureReal_mono fun y hy => Classical.byContradiction (fun h => hy (nonflat_outside y P ho loss data h))
    have h₂ := (mul_le_mul (by nlinarith : (p : ℝ) ≤ p ^ 2)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hg) (by norm_num : (0:ℝ) ≤ 6))
      (by positivity) (sq_nonneg _)).trans (innerCap_rate n p)
    exact h₁.trans ((Tail.data_price P ho).trans (h₂.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (H^2)]) rn)))
  · refine measureReal_le_one.trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (rate2_le_rateR n p) (by positivity)))
    unfold rate2
    rw [← mul_div_assoc, le_div_iff₀ np, one_mul]
    have d := logSize_ge_one n p
    have ds : logSize n p ≤ logSize n p ^ 2 := by nlinarith
    exact (le_of_not_ge hs).trans (mul_le_mul
      (by linarith) ds (by linarith) (by positivity))

end OrdinaryWildThreeHalves.Section811.Bridge
