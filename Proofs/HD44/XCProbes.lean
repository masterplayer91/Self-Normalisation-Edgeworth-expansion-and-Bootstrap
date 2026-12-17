import HD44.XCOrigin
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


open Osc (clip)
variable {c : ℝ}

theorem cut_scaled (n : ℕ) [NeZero n] (cp : 0 < c) (D : Rows m p) (q a : ℝ) :
    cut n (c • D) q a = cut n D q a := by
  have h : gram (c • D) = c^2 • gram D := by
    funext i j
    exact gram_scale c D i j
  rw [←level_gram,←level_gram,h,level_scale n (by positivity)]

theorem probe_scaled (n : ℕ) [NeZero n] (cp : 0 < c) (D : Rows m p) (q a : ℝ)
    (x y : Vec p) (s t : ℝ) (I : Finset (Fin p)) :
    probe n q a (c • D) (c • x) (c • y) s t I = probe n q a D x y s t I := by
  have h : extendRows (c • D) (c • x) (c • y) s t = c • extendRows D x y s t := by
    funext i
    cases i using Fin.cases with
    | zero => simp [extendRows,smul_comm s c]
    | succ i => cases i using Fin.cases <;> simp [extendRows,smul_comm t c]
  have b (j : Fin p) : columnNorm (c • extendRows D x y s t) j =
      c * columnNorm (extendRows D x y s t) j := by
    rw [norm_gram,gram_scale,sqrt_mul (sq_nonneg _),sqrt_sq cp.le,←norm_gram]
  have e (z : Vec m) (j : Fin p) :
      |(∑ i,z i*(c • D) i j)+s*(c • x) j+t*(c • y) j| =
      c * |(∑ i,z i*D i j)+s*x j+t*y j| := by
    rw [←abs_of_pos cp,←abs_mul,abs_of_pos cp]
    simp only [Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,mul_left_comm c]
  simp only [probe,h,b,e,cut_scaled n cp,mul_left_comm _ c,show ∀ x y : ℝ, c * x < c * y ↔ x < y from fun _ _ => ⟨fun h => lt_of_mul_lt_mul_left h cp.le, fun h => mul_lt_mul_of_pos_left h cp⟩]

theorem pop_scaled (n : ℕ) [NeZero n] (x : Vec p) :
    √(n:ℝ) • popDirection n x = clip n x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  funext i
  exact mul_div_cancel₀ _ (sqrt_pos.mpr np).ne'

theorem fourth_scaled (n : ℕ) [NeZero n] (D : Rows m p) (q a : ℝ) (x : Vec p) :
    fourth n q a D (popDirection n x) =
      fourth n q a (√(n:ℝ) • D) (clip n x) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h (s : ℝ) (I : Finset (Fin p)) :
      probe n q a (√(n:ℝ) • D) (clip n x) 0 s 0 I =
        probe n q a D (popDirection n x) 0 s 0 I := by
    simpa only [smul_zero,pop_scaled] using
      probe_scaled n (sqrt_pos.mpr np) D q a (popDirection n x) 0 s 0 I
  simp only [fourth,h]

theorem paired_scaled (n : ℕ) [NeZero n] (D : Rows m p) (q a : ℝ) (x y : Vec p) :
    pairedThird n q a D (popDirection n x) (popDirection n y) =
      pairedThird n q a (√(n:ℝ) • D) (clip n x) (clip n y) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  simp only [←pop_scaled n,pairedThird,probe_scaled n (sqrt_pos.mpr np)]

end HD44.Six.Counts.SparseRank.Pop
