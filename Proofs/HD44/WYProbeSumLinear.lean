import HD44.WYTailPoint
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

namespace Inversion
variable {𝕜 Ω ι : Type} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_rows {f h : Fin n → Ω → 𝕜} {g : Fin n → Fin n → Ω → 𝕜}
    {F : Ω → 𝕜} (r : 𝕜)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i j, Integrable (g i j) μ)
    (hh : ∀ i, Integrable (h i) μ)
    (he : ∀ x, F x = r * (∑ i, f i x) + (1/2) * (∑ i, ∑ j, g i j x) - ∑ i, h i x) :
    (∫ x, F x ∂μ) = r * (∑ i, ∫ x, f i x ∂μ) +
      (1/2) * (∑ i, ∑ j, ∫ x, g i j x ∂μ) - ∑ i, ∫ x, h i x ∂μ := by
  have fi := (integrable_finset_sum univ (fun i _ => hf i)).const_mul r
  have gj (i : Fin n) := integrable_finset_sum univ (fun j _ => hg i j)
  have gi := (integrable_finset_sum univ (fun i _ => gj i)).const_mul (1/2)
  have hi := integrable_finset_sum univ (fun i _ => hh i)
  have both : Integrable (fun x => r * (∑ i, f i x) + (1/2) * (∑ i, ∑ j, g i j x)) μ := fi.add gi
  simp_rw [he]
  rw [integral_sub both hi,integral_add fi gi,integral_const_mul,integral_const_mul,
    integral_finset_sum _ (fun i _ => hf i),integral_finset_sum _ (fun i _ => gj i),
    integral_finset_sum _ (fun i _ => hh i)]
  simp_rw [fun i => integral_finset_sum univ (fun j _ => hg i j)]

theorem real_rows (k : ℕ) (r : ℝ) (f : Fin n → ℂ) (g : Fin n → Fin n → ℂ)
    (h : Fin n → ℂ) :
    (((r:ℂ) * (∑ i, f i) + (1/2) * (∑ i, ∑ j, g i j) - ∑ i, h i) /
      ((2*Real.pi:ℝ):ℂ)^k).re =
    r * (∑ i, (f i / ((2*Real.pi:ℝ):ℂ)^k).re) +
      (1/2) * (∑ i, ∑ j, (g i j / ((2*Real.pi:ℝ):ℂ)^k).re) -
      ∑ i, (h i / ((2*Real.pi:ℝ):ℂ)^k).re := by
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
  simp only [←Complex.ofReal_pow,Complex.div_ofReal_re,Complex.add_re,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  rw [sub_div,add_div,mul_div_assoc,mul_div_assoc]
  simp only [sum_div]

theorem sum_rows [Fintype ι] {f h : Fin n → ι → ℝ} {g : Fin n → Fin n → ι → ℝ}
    {F : ι → ℝ} (r : ℝ)
    (he : ∀ u, F u = r * (∑ i, f i u) + (1/2) * (∑ i, ∑ j, g i j u) - ∑ i, h i u) :
    (∑ u, F u) = r * (∑ i, ∑ u, f i u) +
      (1/2) * (∑ i, ∑ j, ∑ u, g i j u) - ∑ i, ∑ u, h i u := by
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum]
  rw [sum_comm (f:=fun u i => f i u),sum_comm (f:=fun u i => h i u),
    sum_comm (f:=fun u i => ∑ j, g i j u)]
  simp_rw [fun i => sum_comm (s:=univ) (t:=univ) (f:=fun u j => g i j u)]

end Inversion
end HD44.Six.Counts.SparseRank.Tiles
