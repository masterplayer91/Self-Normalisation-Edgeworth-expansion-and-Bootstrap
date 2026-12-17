import Wild45.Rules
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


def raw (ν : ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  ∫ w, w^k ∂(ν : Measure ℝ)

/-- Hypothesis (M) of the manuscript. -/
structure Match (ν : ProbabilityMeasure ℝ) : Prop where
  bounded : ∃ B : ℝ, 0 < B ∧ ∀ᵐ w ∂(ν : Measure ℝ), |w| ≤ B
  mean : (∫ w, w ∂(ν : Measure ℝ)) = 0
  square : raw ν 2 = 1
  cube : raw ν 3 = 1
  ac : (ν : Measure ℝ) ≪ volume

theorem pow_i {ν : ProbabilityMeasure ℝ} (h : Match ν) (k : ℕ) :
    Integrable (fun w => w^k) (ν : Measure ℝ) := by
  obtain ⟨B,bp,hb⟩ := h.bounded
  apply Integrable.mono' (integrable_const (B^k)) (by fun_prop)
  filter_upwards [hb] with w hw
  simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg w) hw k

/-- The moment constraint gives a quantitative lower bound, even without
using absolute continuity. -/
theorem fourth_ge {ν : ProbabilityMeasure ℝ} (h : Match ν) : 2 ≤ raw ν 4 := by
  let m := (ν : Measure ℝ)
  have ii : Integrable (fun w => w) m := by simpa [m] using pow_i h 1
  have h0 : 0 ≤ (∫ w, w^4 - 2*w^3 - w^2 + 2*w + 1 ∂m) := by
    apply integral_nonneg
    intro w
    dsimp
    nlinarith [sq_nonneg (w^2-w-1)]
  have i : Integrable (fun w => w^4 - 2*w^3) m :=
    (pow_i h 4).sub ((pow_i h 3).const_mul 2)
  have j : Integrable (fun w => w^4 - 2*w^3 - w^2) m := i.sub (pow_i h 2)
  have k : Integrable (fun w => w^4 - 2*w^3 - w^2 + 2*w) m := j.add (ii.const_mul 2)
  rw [integral_add k (integrable_const _), integral_add j (ii.const_mul 2),
      integral_sub i (pow_i h 2), integral_sub (pow_i h 4) ((pow_i h 3).const_mul 2),
      integral_const_mul, integral_const_mul] at h0
  have sq := h.square
  have cb := h.cube
  unfold raw at sq cb ⊢
  simp [m,h.mean,sq,cb] at h0
  linarith

def combine (v w : ℝ) := (8*v - 5*w)/3

theorem two_run_moments :
    combine 3 (21/5) = 1 ∧ combine 15 (223/7) = -275/21 ∧
    1 - combine 15 (223/7) = 296/21 := by norm_num [combine]

end Wild45
#print axioms Wild45.fourth_ge
#print axioms Wild45.two_run_moments
