import HD44.TrialPolyUniform
import HD44.GJetAdditive
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {i : ι} {y : (ι → ℝ) × ℝ} {J : ι → ℝ} {nn : ∀ u, 0 ≤ J u} {a c L : ℝ}

/-- At a single output coordinate only the diagonal and level axes matter. -/
theorem diagonal_cost {j : ι} {F U V : (ι → ℝ) × ℝ → ℝ}
    (hJ : J j ≤ 4) (q : ℝ) (nn : ∀ i, 0 ≤ J i)
    (hv : along ((frame q J nn).axis none) F =ᶠ[𝓝 y] V)
    (hu : along ((frame q J nn).axis (some j)) F =ᶠ[𝓝 y] U)
    (hz : ∀ i, i ≠ j → along ((frame q J nn).axis (some i)) F =ᶠ[𝓝 y] fun _ => 0)
    (k : ℕ) :
    let d := frame q J nn
    horizontal d y k F = d.cost y k true U ∧
    d.cost y (k+1) true F ≤ |F y| + (d.cost y k true V + 5 * d.cost y k true U) := by
  let d := frame q J nn
  change horizontal d y k F = d.cost y k true U ∧ d.cost y (k+1) true F ≤ _
  constructor
  · unfold horizontal
    rw [sum_eq_single j,d.congr y _ _ hu]
    · intro i _ hi
      rw [d.congr y _ _ (hz i hi),d.zero_cost]
    · simp
  · rw [Frame.cost,Fintype.sum_option,sum_eq_single j]
    · rw [d.congr y _ _ hv,d.congr y _ _ hv,d.congr y _ _ hu,d.congr y _ _ hu,
        show d.fee true none = 0 from rfl,zero_mul,add_zero,
        show d.fee true (some j) = J j from rfl]
      refine add_le_add le_rfl (add_le_add le_rfl ?_)
      have a := mul_le_mul hJ (d.off y k true U) (d.pos y k false U) (by norm_num)
      linarith
    · intro i _ hi
      rw [d.congr y _ _ (hz i hi),d.congr y _ _ (hz i hi),d.zero_cost,d.zero_cost]
      simp
    · simp

theorem constant_cost (d : Frame ι E) (x : E) (a : ℝ) (k : ℕ) (b : Bool) :
    d.cost x k b (fun _ => a) = |a| := by
  cases k with
  | zero => rfl
  | succ k =>
    have hf : ∀ v : E, along v (fun _ => a) = fun _ => 0 := by
      intro v
      funext w
      rw [along,fderiv_const_apply,ContinuousLinearMap.zero_apply]
    simp [Frame.cost,hf,d.zero_cost]

theorem scale_cost {F : E → ℝ} (d : Frame ι E) (x : E) (a : ℝ) (k : ℕ) (b : Bool)
    (hf : ContDiffAt ℝ ∞ F x) :
    d.cost x k b (fun z => a * F z) = |a| * d.cost x k b F := by
  induction k generalizing b F with
  | zero => simp [Frame.cost,abs_mul]
  | succ k ih =>
    rw [Frame.cost,Frame.cost,abs_mul,mul_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    have h : along (d.axis i) (fun z => a * F z) =ᶠ[𝓝 x] fun z => a * along (d.axis i) F z := by
      filter_upwards [diff_near hf] with y hy
      rw [along,(hy.hasFDerivAt.const_mul a).fderiv]
      rfl
    rw [d.congr x _ _ h,d.congr x _ _ h,ih _ (smooth_along hf _),ih _ (smooth_along hf _)]
    ring

end HD44.Six.Counts.SparseRank.TrialPoly
