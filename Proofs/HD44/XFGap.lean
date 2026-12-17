import HD44.XFLight
import HD44.XDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}

variable {F : Fin p → Osc.Cubic p} {v : I → ℝ}

theorem small_ratio (_cn : 0 ≤ C) (kd : (k:ℝ) ≤ Dsize n p)
    (hd : C ≤ Dsize n p) (ep : eps n p ≤ 1) :
    C*((k:ℝ)*Dsize n p)/n ≤ 1 := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n)),one_mul]
  refine (mul_le_mul hd (mul_le_mul_of_nonneg_right kd dx.le) (by positivity) dx.le).trans ?_
  rw [show Dsize n p * (Dsize n p * Dsize n p) = Dsize n p^3 by ring,←scale_sq]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ eps_pos.le ep)

theorem basic_gap (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (bp : 0 < b) (ru : ρ < 1)
    (norm : ∀ j, (F j).Normalized n P A)
    (ss : ∀ j, |s j| = 1) (kd : (I.card:ℝ) ≤ Dsize n p)
    (lo : 1 ≤ len I v) (hi : len I v ≤ n)
    (sm : 16*M*goalRate n p ≤ gapConstant b ρ/2) :
    gapConstant b ρ/2 * min 1 ((len I v)^2/n) ≤
      1 - ‖∫ x, Complex.exp ((Retain.score n (signDir s (extendI I v)) x : ℂ)*Complex.I)
        ∂(P:Measure (Vec p))‖^2 := by
  have vp := zero_lt_one.trans_le lo
  let z := fun j => extendI I v j / len I v
  have hz : On z I := by
    intro j hj
    simp [z,extendI,hj]
  have un : ∑ j,z j^2 = 1 := by
    simp only [z,div_pow,←Finset.sum_div]
    have h : (len I v)^2 = ∑ j,extendI I v j^2 := Real.sq_sqrt (by positivity)
    rw [←h,div_self (by positivity)]
  let r := fun j (_i : Fin (F j).count) => (0:ℝ)
  have h : ∀ j i,|r j i| ≤ 0 := by simp [r]
  have en := energy norm h ss un
  have ac : mass n (Retain.coeff n F r s z) ≤ 1 := by
    simpa using total_mass norm h ss hz un kd
  have gp := gap_trimmed law.mom mn law.gap bp ac en (len I v)
  have eq : (fun x => len I v * poly (Retain.coeff n F r s z) (clip n x)) =
      Retain.score n (signDir s (extendI I v)) := by
    change testPhase n (Retain.coeff n F r s z) (len I v) = _
    rw [←exact_phase]
    funext x
    rw [rowPhase, Retain.score, Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    simp only [r,gradW,sq, mul_zero,zero_mul,zero_div,sum_const_zero,sub_zero,z,signDir]
    rw [←mul_assoc, mul_div_cancel₀ _ vp.ne']
    ring
  rw [eq,abs_of_pos vp] at gp
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have vs : len I v/n ≤ min 1 ((len I v)^2/n) :=
    le_min ((div_le_one np).mpr hi) (div_le_div_of_nonneg_right (by nlinarith only [lo]) np.le)
  have d := mul_le_mul sm vs (by positivity) (half_pos (gap_pos bp ru)).le
  rw [show 16*M*goalRate n p*(len I v/n) = 16*M*1*len I v * widthScale n p by
    unfold goalRate widthScale;ring] at d
  unfold Wild45.phi at gp
  linarith only [gp,d]

end Annulus
end HD44.Six.Counts.SparseRank.Pop
