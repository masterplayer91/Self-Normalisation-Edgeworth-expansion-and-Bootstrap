import HD44.WZDCTLimit
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}


variable {A B H C : ℝ} {f : (I → ℝ) → (I → ℝ) → ℂ}
variable {jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}

variable {ι : Type}

namespace Inversion

theorem density_linear (s : Finset ι) (a : ι → ℝ)
    (f : ι → (I → ℝ) → (I → ℝ) → ℂ) (x : I → ℝ) (hi : ∀ i ∈ s, Integrable (f i x)) :
    density (fun x v => ∑ i ∈ s, (a i:ℂ) * f i x v) x =
      ∑ i ∈ s, a i * density (f i) x := by
  unfold density
  rw [integral_finset_sum s (fun i h => (hi i h).const_mul (a i:ℂ))]
  simp only [integral_const_mul,←Complex.ofReal_pow,Complex.div_ofReal_re,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    sum_div,mul_div_assoc]

theorem space_linear (n : ℕ) [NeZero n] (s : Finset ι) (a : ι → ℝ)
    (f : ι → (I → ℝ) → (I → ℝ) → ℂ)
    (cf : ∀ i ∈ s, Measurable (Function.uncurry (f i)))
    (bd : ∀ i ∈ s, ∃ A, Decay n A (f i)) (E : Set (I → ℝ)) :
    (∫ x in E, density (fun x v => ∑ i ∈ s, (a i:ℂ) * f i x v) x) =
      ∑ i ∈ s, a i * ∫ x in E, density (f i) x := by
  have den (i) (h : i ∈ s) : IntegrableOn (density (f i)) E := by
    obtain ⟨A,bi⟩ := bd i h
    exact (density_int (cf i h) bi).integrableOn
  have fr (x : I → ℝ) (i) (h : i ∈ s) : Integrable (f i x) := by
    obtain ⟨A,bi⟩ := bd i h
    exact frequency_int (cf i h) bi x
  simp_rw [fun x => density_linear s a f x (fr x)]
  rw [integral_finset_sum s (fun i h => (den i h).const_mul (a i))]
  simp only [integral_const_mul]

end Inversion

/-- The decay constants of the individual summands can vary freely. -/
theorem mass_linear (n : ℕ) [NeZero n] (s : Finset ι) (a : ι → ℝ)
    (f : ι → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (cf : ∀ i ∈ s, ∀ u, Measurable (Function.uncurry (f i u)))
    (bd : ∀ i ∈ s, ∃ A, ∀ u, Inversion.Decay n A (f i u)) (z : Vec p) :
    fullMass I z (fun u x v => ∑ i ∈ s, (a i:ℂ) * f i u x v) =
      ∑ i ∈ s, a i * fullMass I z (f i) := by
  unfold fullMass
  simp only [mul_sum]
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro u _
  refine Inversion.space_linear n s a (fun i => f i u) (fun i h => cf i h u) ?_
    (Uniform.Cubic.orthant I z)
  intro i h
  obtain ⟨A,bi⟩ := bd i h
  exact ⟨A,bi u⟩
end HD44.Six.Counts.SparseRank.Tiles
