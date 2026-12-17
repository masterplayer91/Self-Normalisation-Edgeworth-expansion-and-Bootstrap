import SelfNormalized.Section838StripTilt
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 3000000

def rowScore (P : ProbabilityMeasure (Fin p → ℝ)) (w : Weights ι p) (τ d : ℝ) :=
  scoreFn (P:Measure (Fin p → ℝ)) τ d w.forms.quad w.forms.cube w.forms.envelope w.lin

theorem actual_score (law : dataClass P M κ U) (mn : 0 ≤ M)
    (w : Weights ι p) (τ d : ℝ) :
    HasScore (P : Measure (Fin p → ℝ)) (rowScore P w τ d) (energy M τ) := by
  have mom : Moments (P : Measure (Fin p → ℝ)) M :=
    ⟨fun j => (law.1 j).1,fun j => (law.1 j).2.2.1,fun j => (law.1 j).2.2.2⟩
  exact (w.forms.model (w.marginal mom) mn).aug_score (w.projection mom mn).1 τ d

/-- The linear statistic used in the moving-strip lemma has normalization
sqrt(logSize) times the *full* denominator in a block of any size. -/
def scaled (n : ℕ) (g : ℝ) (Y : (Fin p → ℝ) → ℝ) (v : Fin p → ℝ) :=
  (g / √(logSize n p))*Y v

theorem shift_exact [NeZero n] [NeZero p] [NeZero m]
    (Y : (Fin p → ℝ) → ℝ) (g : ℝ) (x : Rows m p) :
    shift n (scaled n g Y) x = g*(m/(n:ℝ))*empirical Y x := by
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have sp := (sqrt_pos.mpr dp).ne'
  unfold shift scaled empirical
  rw [← mul_sum]
  rw [← mul_assoc,mul_div_cancel₀ _ sp]
  conv_rhs =>
    rw [show g*((m:ℝ)/n)*((∑ i,Y (x i))/(m:ℝ)) =
        (g*(∑ i,Y (x i))/(n:ℝ))*((m:ℝ)/(m:ℝ)) by ring,div_self mp,mul_one]

theorem full_shift [NeZero n] [NeZero p]
    (Y : (Fin p → ℝ) → ℝ) (g : ℝ) (x : Rows n p) :
    shift n (scaled n g Y) x = g*empirical Y x := by
  rw [shift_exact,div_self (by exact_mod_cast NeZero.ne n),mul_one]

theorem scaled_score [NeZero n] [NeZero p]
    (score : HasScore (P : Measure (Fin p → ℝ)) Y M) (mn : 0 ≤ M)
    (gn : 0 ≤ g) (gb : g ≤ B*√(logSize n p)) :
    Score P (scaled n g Y) (B^2*M) := by
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have z := score.scale (g / √(logSize n p))
  have ub := (div_le_iff₀ (sqrt_pos.mpr dp)).mpr gb
  exact ⟨z.meas,z.int,z.zero,⟨z.meas.pow_const 2, fun _ => sq_nonneg _,z.second,
    z.est.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ub 2) mn)⟩⟩

#print axioms actual_score
#print axioms scaled_score
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
