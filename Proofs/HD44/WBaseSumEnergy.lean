import HD44.WBaseDef
import HD44.WTailTilt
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

namespace BaseSum

def mixed (Y : Rows n p) (s d θ : Vec p) :=
  (∑ i,∑ j,signDir s d i * gram (trim Y) i j * signDir s θ j)/n

theorem mixed_symm (Y : Rows n p) (s d θ : Vec p) :
    mixed Y s d θ = mixed Y s θ d := by
  unfold mixed
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show gram (trim Y) j i = gram (trim Y) i j by simp only [gram,mul_comm (trim Y _ j)]]
  ring

theorem paired (hd : On d I) (th : Through Y I s θ (extendI I x)) :
    mixed Y s d θ = ∑ i,d i*extendI I x i := by
  unfold mixed
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · rw [←th i hi,Finset.sum_div,mul_sum]
    exact sum_congr rfl fun j _ => by simp only [signDir]; ring
  simp [signDir,hd i hi]

theorem quadratic_diff (Y : Rows n p) (s d θ : Vec p) :
    MarkLF.quadratic Y (signDir s (d - θ)) =
      MarkLF.quadratic Y (signDir s d) + MarkLF.quadratic Y (signDir s θ) - 2*mixed Y s d θ := by
  rw [two_mul, mixed_symm Y s d θ]
  conv_rhs => rhs;rhs;rw [mixed_symm]
  unfold MarkLF.quadratic mixed
  rw [←add_div,←add_div,←sub_div]
  congr 1
  simp only [←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply,signDir]; ring

theorem energy_lower (reg : Correction.Regular P M Y) (sp : spectralBounds P κ K)
    (size : (I.card:ℝ) ≤ Dsize n p) (ss : ∀ j, |s j| = 1)
    (ht : On θ I) (th : Through Y I s θ (extendI I x))
    (lp : 0 < len I x) :
    -(∑ i,θ i*extendI I x i)/2 ≤ (K+1) * ((I.card:ℝ)*Dsize n p) -
      √(I.card:ℝ)*√(Dsize n p)*len I x := by
  obtain ⟨d,hd,de,dx⟩ := spatial_tilt n lp
  have bound : MarkLF.quadratic Y (signDir s d) ≤ (K+1) * ((I.card:ℝ)*Dsize n p) := by
    rw [← MarkLF.freq_quad]
    simpa only [Uniform.Cubic.sign_norm ss,de,one_mul] using
      Uniform.Cubic.freq_energy reg sp (Uniform.Cubic.sign_on s hd) size
  have sq (d : Vec p) : 0 ≤ MarkLF.quadratic Y (signDir s d) := by
    rw [← MarkLF.freq_quad]; positivity
  have h := sq (d-θ)
  rw [quadratic_diff,paired hd th,dx,energy_at ht th] at h
  linarith only [sq d,bound,h]

end BaseSum

end HD44.Six.Counts.SparseRank.Tiles
