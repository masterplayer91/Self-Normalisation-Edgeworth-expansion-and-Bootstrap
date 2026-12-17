import HD44.XGPoly
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

namespace Poly
open Tiles (c4 c33)
variable {f g : ℝ → ℂ}
theorem Formula.add (hf : Formula f) (hg : Formula g) : Formula (fun d => f d + g d) := by
  intro d
  dsimp only
  rw [hf d,hg d]
  simp only [mul_add,sum_add_distrib]

theorem Formula.scale (hf : Formula f) (c : ℂ) : Formula (fun d => c * f d) := by
  intro d
  dsimp only
  rw [hf d,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem Formula.sub (hf : Formula f) (hg : Formula g) : Formula (fun d => f d - g d) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem poly (a b c d e f : ℂ) :
    Formula (fun t => a*(t:ℂ)^1 + b*(t:ℂ)^2 + c*(t:ℂ)^3 + d*(t:ℂ)^4 +
      e*(t:ℂ)^5 + f*(t:ℂ)^6) :=
  ((((((basis 1 (by decide) (by decide)).scale a).add
    ((basis 2 (by decide) (by decide)).scale b)).add
    ((basis 3 (by decide) (by decide)).scale c)).add
    ((basis 4 (by decide) (by decide)).scale d)).add
    ((basis 5 (by decide) (by decide)).scale e)).add
    ((basis 6 (by decide) (by decide)).scale f)

theorem scalar4 (a b c : ℂ) :
    Formula (fun t => c4 ((t:ℂ)*a) ((t:ℂ)*b) ((t:ℂ)*c)) := by
  convert poly c (b^2/2) (a^2*b/2) (a^4/24) 0 0 using 1
  funext t; unfold c4; ring

theorem scalar33 (a b c d e : ℂ) :
    Formula (fun t => c33 ((t:ℂ)*a) ((t:ℂ)*b) ((t:ℂ)*c) ((t:ℂ)*d) ((t:ℂ)*e)) := by
  convert poly 0 0 (a*b*e) (a*b*c*d) ((a^3*b*d+a*b^3*c)/6) (a^3*b^3/36) using 1
  funext t; unfold c33; ring

theorem scalar22 (a b c : ℂ) :
    Formula (fun t => ((t:ℂ)^2*a/2+(t:ℂ)*b)^2/2+(t:ℂ)*c) := by
  convert poly c (b^2/2) (a*b/2) (a^2/8) 0 0 using 1
  funext t; ring

theorem Formula.integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ → ℂ} (hf : ∀ w, Formula (f w)) (hi : ∀ t, Integrable (fun w => f w t) μ) :
    Formula (fun t => ∫ w, f w t ∂μ) := by
  intro d
  dsimp only
  simp_rw [fun w => hf w d]
  rw [integral_finset_sum univ (fun i _ => (hi (node i)).const_mul (weight d i:ℂ))]
  simp only [integral_const_mul]
end Poly

end HD44.Six.Counts.SparseRank.Pop
