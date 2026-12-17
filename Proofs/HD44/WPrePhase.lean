import HD44.WPreScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}

open Uniform.Cubic (scaleB heightB)
variable {T j₀ : ℝ} {v : I → ℝ}


/-- The logarithmic change in the Fourier prefactor from adding the smoothing
variance. Both the cross term and the quadratic correction are retained. -/
def prePhase (I : Finset (Fin p)) (θ : Vec p) (σ : ℝ) (v : I → ℝ) :=
  Uniform.Cubic.pair (σ^2/2*((∑ j,θ j^2)-len I v^2))
    (σ^2*(∑ j, θ j*extendI I v j))

theorem prefactor_shift (I : Finset (Fin p)) (θ x : Vec p) (σ : ℝ) (v : I → ℝ) :
    prefactor I θ x σ v - prefactor I θ x 0 v =
      (Complex.exp (prePhase I θ σ v) - 1) * prefactor I θ x 0 v := by
  unfold prefactor prePhase Uniform.Cubic.pair
  rw [sub_mul,one_mul,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem prefactor_zero_norm (I : Finset (Fin p)) (θ x : Vec p) (v : I → ℝ) :
    ‖prefactor I θ x 0 v‖ = exp (-(∑ j,θ j*x j)) := by
  rw [prefactor,Complex.norm_exp]
  simp [Uniform.Cubic.pair]

theorem cross_bound (I : Finset (Fin p)) (θ : Vec p) (v : I → ℝ) :
    |∑ j,θ j*extendI I v j| ≤ ((∑ j,θ j^2)+len I v^2)/2 := by
  rw [len,Real.sq_sqrt (by positivity),←sum_add_distrib,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (θ j+extendI I v j)],
    by linarith only [sq_nonneg (θ j-extendI I v j)]⟩

theorem phase_bound (I : Finset (Fin p)) (θ : Vec p) (σ : ℝ) (v : I → ℝ) :
    ‖prePhase I θ σ v‖ ≤ σ^2 * ((∑ j,θ j^2)+len I v^2) := by
  unfold prePhase Uniform.Cubic.pair
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ σ^2/2),abs_of_nonneg (sq_nonneg σ)]
  have a : |(∑ j,θ j^2)-len I v^2| ≤ (∑ j,θ j^2)+len I v^2 := by
    have w : 0 ≤ ∑ j,θ j^2 := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith [sq_nonneg (len I v)]⟩
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg σ),
    mul_le_mul_of_nonneg_left (cross_bound I θ v) (sq_nonneg σ)]

theorem phase_scale (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hv : v ∈ innerBall n I H) (σ : ℝ) :
    ‖prePhase I θ σ v‖ ≤ (σ^2 * ((I.card:ℝ)*Dsize n p)) * preSize L H := by
  have dn := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have z := pow_le_pow_left₀ (show 0 ≤ len I v from sqrt_nonneg _)
    (show len I v ≤ H*√(I.card:ℝ)*√(Dsize n p) from hv) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt dn] at z
  have h := tp.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [mul_assoc,preSize]
  exact (phase_bound I θ σ v).trans
    (mul_le_mul_of_nonneg_left (by linarith only [z,h]) (sq_nonneg _))

end HD44.Six.Counts.SparseRank.Tiles
