import HD44.FaceTilt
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

open GaussianPair Winner
theorem height_rate (std : standardRows P) (reg : Regular P M x)
    (j : Fin p) : Dsize n p * (1-height x j) ≤ 1 := by
  have d := (zero_le_one.trans (size_lb (n:=n) (p:=p)))
  have h : height x j ^2 = gram (trim x) j j / n := by
    unfold height columnNorm gram
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    simp [sq]
  have a := (close_trimmed reg.rs reg.reg reg.mn (by norm_num : (1:ℝ) ≤ 4) j j).trans reg.width
  rw [(std j).2,←h] at a
  rcases le_total (height x j) 1 with e|e
  · have u : 1-height x j ≤ |height x j ^2 - 1| := by
      nlinarith [height_nn x j,neg_le_abs (height x j ^2-1)]
    exact (mul_le_mul_of_nonneg_left u d).trans a
  exact (mul_nonpos_of_nonneg_of_nonpos d (sub_nonpos.mpr e)).trans zero_le_one

theorem cutoff_lower (std : standardRows P) (reg : Regular P M x)
    (loc : Location n p q T) (gt : Gate (trim x) q η T) (ct : central η t) (j : Fin p) :
    q*(q-cutoff x j t) ≤ T := by
  have g : q ≤ inverse (trim x) t :=
    (gt.compare ct).mp (gt.low.trans (by linarith [ct.1,gt.ep]))
  have b : q^2*(1-height x j) ≤ T := by
    rcases le_total 1 (height x j) with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr h)).trans gt.tp.le
    have a := mul_le_mul_of_nonneg_left (height_rate std reg j) gt.tp.le
    linarith only [a,mul_le_mul_of_nonneg_right loc.up (sub_nonneg.mpr h)]
  unfold cutoff
  linarith only [b, mul_le_mul_of_nonneg_left g (mul_nonneg gt.qp.le (height_nn x j))]

theorem guard_eq (std : standardRows P) (reg : Regular P M x)
    (loc : Location n p q T) (gt : Gate (trim x) q η T) (ct : central η t)
    (cu : c ≤ 1) (app : AtCenter q c L t F x d) (j : Fin p) :
    guard q T F j x = gap q F j x := by
  have h : q*(q-F j x) ≤ T+1 := by
    have u := (app j).trans (min_le_left _ _)
    linarith only [cutoff_lower std reg loc gt ct j,u,cu,
      mul_le_mul_of_nonneg_left (le_abs_self (cutoff x j t-F j x)) gt.qp.le]
  exact max_eq_left ((sub_nonpos.mpr h).trans (mul_nonneg gt.qp.le (abs_nonneg _)))

theorem reg_of_limit (mn : 0 ≤ M) (en : 0 < η)
    (std : standardRows P) (rs : goalRate n p < limit η M K) (des : Mill.design P M x) :
    Regular P M x := by
  obtain ⟨r1,r2⟩ := lt_min_iff.mp rs
  have tp := cost_pos en K
  have cp : 0 < tolerance η K := lt_min (by norm_num) (div_pos
    (div_pos (step_pos en) (by norm_num)) tp)
  have sm : widthGram n p M 4 ≤ 1 :=
    (width_small mn cp r1).trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨rt,_,lg⟩ := smallness mn r2
  exact ⟨mn,des,rt,lg,sm,from_design std mn des rt sm⟩

end Correction
end HD44.Six
