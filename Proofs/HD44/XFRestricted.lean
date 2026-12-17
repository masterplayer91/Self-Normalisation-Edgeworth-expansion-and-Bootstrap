import HD44.XFEntry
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
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

open TrialPoly (Coord covar entryD)
variable {Q : Mat p}
theorem pure_mass (c : ChartBounds P n Q q a B)
    (h : (∑ j, ‖Uniform.Cubic.pair (θ j) (d j)‖) ≤ A*√(Dsize n p))
    (an : 0 ≤ A) (bn : 0 ≤ B) (lo : 1 ≤ k) (hi : k ≤ 2) :
    (∑ u : Fin k → Coord p,
      ‖applyVec θ d (fun j => entryD (movingFace P n q a j) 0 k (fun i => covar (u i))) -
        applyVec θ d (fun j => entryD (chart n Q q a j) 0 k u)‖) ≤ A*(B*eps n p^2) := by
  simp only [apply_sub]
  exact apply_mass _ h (fun j => c.pure j k lo hi) an (by positivity)

theorem third_mass (c : ChartBounds P n Q q a B)
    (h : (∑ j, ‖Uniform.Cubic.pair (θ j) (d j)‖) ≤ A*√(Dsize n p))
    (an : 0 ≤ A) (bn : 0 ≤ B) (lo : 1 ≤ k) (hi : k ≤ 2) :
    (∑ u : Fin k → Slot p, if SingleThird u then
      ‖applyVec θ d (fun j => entryD (movingFace P n q a j) 0 k u)‖ else 0) ≤
        A*(B*eps n p) := by
  let r := fun (u : Fin k → Slot p) j =>
    if SingleThird u then entryD (movingFace P n q a j) 0 k u else 0
  have hr (j) : √(Dsize n p) * (∑ u, |r u j|) ≤ B*eps n p := by
    refine le_trans ?_ (c.third j k lo hi)
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply sum_le_sum
    intro u _
    unfold r
    split_ifs <;> simp
  refine le_trans ?_ (apply_mass r h hr an (mul_nonneg bn eps_pos.le))
  apply sum_le_sum
  intro u _
  by_cases b : SingleThird u
  · simp [b,r]
  · simp [b]

theorem vec_one {α β : Type} (f : α → β) (i : α) :
    (fun z => f (![i] z)) = ![f i] := by
  funext j
  fin_cases j; rfl

theorem vec_two {α β : Type} (f : α → β) (i j : α) :
    (fun z => f (![i,j] z)) = ![f i,f j] := by
  funext z
  fin_cases z <;> rfl

theorem num_bound (ss : ∀ j, |s j| = 1)
    (h : (∑ j, ‖Uniform.Cubic.pair (θ j) (d j)‖) ≤ A*√(Dsize n p)) :
    (∑ j,‖numArg n (signDir s θ) (signDir s d) j‖) ≤ A := by
  have dx := sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have y (i) : Uniform.Cubic.pair (signDir s θ i) (signDir s d i) =
      Uniform.Cubic.pair (θ i) (d i)*(s i:ℂ) := by
    simp only [signDir,Uniform.Cubic.pair,Complex.ofReal_mul]
    ring
  simp only [numArg,y,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos dx,ss,mul_one,←sum_div]
  exact (div_le_iff₀ dx).mpr h

lemma half_le (x : ℂ) : ‖x/2‖ ≤ ‖x‖ := by
  rw [norm_div,Complex.norm_ofNat]
  exact div_le_self (norm_nonneg _) (by norm_num)

end Annulus
end HD44.Six.Counts.SparseRank.Pop
