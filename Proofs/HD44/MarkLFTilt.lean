import HD44.MarkLFDamping
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

def gap (ν : ProbabilityMeasure ℝ) (c : ℝ) :=
  0 < c ∧ c ≤ 1 ∧ ∀ z t : ℂ, |z.re| ≤ 1 → |t.re| ≤ 1 →
    ‖∫ x,Complex.exp (row z t x) ∂(ν:Measure ℝ)‖ ≤
      exp (-(c*min 1 (z.im^2))) * ∫ x,‖Complex.exp (row z t x)‖ ∂(ν:Measure ℝ)

theorem strong_gap (hv : ν = W₁ ∨ ν = W₂) : ∃ c, gap ν c := by
  have ac : (ν:Measure ℝ) ≪ volume := by
    rcases hv with rfl|rfl
    · exact ac1
    · exact ac2
  obtain ⟨d,dp,hd⟩ := poly_gap (ν:Measure ℝ) ac 2 (by decide)
  let c := min 1 (d/(2*exp (2*21)^2))
  refine ⟨c,by unfold c;positivity,min_le_left ..,?_⟩
  intro z t za ta
  simp_rw [tilted_pair hv,row_norm]
  have cap (x) : |realRow z.re t.re x| ≤ 21 :=
    (real_cap _ _ _).trans (by linarith)
  let g := realRow z.re t.re
  have bg := real_bd z.re t.re
  let q := rowTilt ν g bg.m cap
  have m : Measurable (P2 z.im t.im) := by unfold P2 phase;fun_prop
  have l := tilt_loss ν bg.m cap m
  let v := ‖phi (q:Measure ℝ) (P2 z.im t.im)‖
  have g1 : d * min 1 (z.im^2) ≤ exp (2*21)^2 * (1-v^2) :=
    (hd ![z.im,t.im] 0).trans l
  have g2 : c*min 1 (z.im^2) ≤ 1-v := by
    refine (mul_le_mul_of_nonneg_right (show c ≤ d/(2*exp (2*21)^2) from min_le_right ..)
      (show 0 ≤ min 1 (z.im^2) by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [g1,mul_nonneg (sq_nonneg (exp (2*21))) (sq_nonneg (1-v))]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => (exp_pos _).le)
  change v ≤ _
  linarith [add_one_le_exp (-(c*min 1 (z.im^2)))]

def loss (c : ℝ) (z : ℂ) := if |z.re| ≤ 1 then c*min 1 (z.im^2) else 0

theorem loss_cap (h : gap ν c) (z : ℂ) : loss c z ≤ 1 := by
  unfold loss
  split
  · exact (mul_le_mul h.2.1 (min_le_left ..) (by positivity) zero_le_one).trans_eq (one_mul _)
  · exact zero_le_one

theorem row_loss (h : gap ν c) (z t : ℂ) (ht : |t.re| ≤ 1) :
    ‖∫ x,Complex.exp (row z t x) ∂(ν:Measure ℝ)‖ ≤
      exp (-(loss c z)) * ∫ x,‖Complex.exp (row z t x)‖ ∂(ν:Measure ℝ) := by
  unfold loss
  split
  · exact h.2.2 z t ‹_› ht
  · rw [neg_zero,exp_zero,one_mul]
    exact norm_integral_le_integral_norm _

end HD44.Six.MarkLF
