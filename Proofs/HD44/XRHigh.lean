import HD44.XRWave
import HD44.XRProxy
import HD44.XRUniform
import HD44.XHInner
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


variable {L : ℝ}
theorem paired_high (mn : 0 ≤ M) (lh : 3 ≤ L) (hh : 1 ≤ H) :
    ∃ G : ℝ, 0 ≤ G ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    goalRate n p < τ → ∀ P : RowLaw p, standardRows P → Sixth (P:Measure (Vec p)) M →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, let a := numArg n θ d
    ∑ j, ‖a j‖ ≤ L*I.card → ∀ (ι : Type) [Fintype ι], 4 ≤ Fintype.card ι →
    (Fintype.card ι:ℝ) ≤ H*(I.card * Dsize n p) → ∀ j : ι → Slot p,
    ‖marked P n θ d j‖ ≤ ‖Complex.exp ((n:ℂ)*quadSigma P n a)‖ *
      exp (G*I.card) * goalRate n p * exp (G*Fintype.card ι) := by
  have lo : 1 ≤ L := by linarith
  obtain ⟨C,cn,τ,tp,t⟩ := inner_high mn H L hh lo
  obtain ⟨B,bo,δ,dp,g⟩ := row_uniform mn lo
  refine ⟨C+3,by positivity,min τ δ,lt_min tp dp,?_⟩
  intro n p _ _ rate P std mom I ine ko θ d a ha ι _ ro rz j
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have lp := one_le_mul_of_one_le_of_one_le lo kp
  let b : Slot p → ℂ := 0
  have hb : ∑ j, ‖b j‖ ≤ 3 := by simp [b]
  obtain ⟨us,rs,sm,_,er,_,cov,_,_⟩ :=
    g n p (lt_min_iff.mp rate).2 P std mom I ine ko a b ha hb
  obtain ⟨s,gr,_⟩ := raw_graded n mn mom lp ha (b:=b)
    (by simpa [b] using zero_le_one.trans lp) (rs.trans (by norm_num))
  have bz (d : ℕ) (x : Vec p) : mark P n b d x = 0 := by simp [b,mark]
  have eu := eps_pos (n:=n) (p:=p)
  obtain ⟨A,ap,ax,an⟩ := gr.proxy (σ:=quadSigma P n a) (by positivity) us rs sm er
    (by simpa only [Uniform.Cubic.Weighted.a2,Uniform.Cubic.Weighted.p2,bz,add_zero] using cov)
  simp only [Uniform.Cubic.Weighted.transform,bz,add_zero] at ax
  unfold marked
  simp_rw [rawWave_eq]
  refine (t n p (lt_min_iff.mp rate).1 P mom I ine ko a ha A ap ax ι ro rz j).trans ?_
  have gn : 0 ≤ goalRate n p := by rw [←rate_eq]; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right an
    (exp_pos _).le) gn) ?_
  let m := ‖Complex.exp ((n:ℂ)*quadSigma P n a)‖
  calc
    _ = m * exp (3 + (C*I.card+C*Fintype.card ι)) * goalRate n p := by
      rw [exp_add 3, ←mul_assoc]
    _ ≤ m * exp ((C+3)*I.card+(C+3)*Fintype.card ι) * goalRate n p := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (norm_nonneg _)) gn
      linarith only [kp,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
    _ = _ := by rw [exp_add]; unfold m; ring

end HD44.Six.Counts.SparseRank.Pop
