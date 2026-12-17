import HD44.RInterOutputScale
import HD44.TrialPolyFloor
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

def projectionPrice (C T : ℝ) := C + ((levelFloor T)^2)⁻¹

theorem projection_cost (loc : Location n p q T) (hJ : J i ≤ 4) (nn : ∀ u, 0 ≤ J u)
    (hr : |y.2| ≤ C*q) (k : ℕ) :
    (frame q J nn).cost y k true Prod.snd ≤ projectionPrice C T * q := by
  let d := frame q J nn
  have he : ∀ v : (ι → ℝ) × ℝ, along v Prod.snd = fun _ => v.2 := by
    intro v
    funext z
    rw [along,hasFDerivAt_snd.fderiv]
    rfl
  have h := (diagonal_cost (y:=y) (F:=Prod.snd) (U:=fun _ => 0) (V:=fun _ => q⁻¹)
    hJ q nn (by rw [he]; exact EventuallyEq.rfl) (by rw [he]; exact EventuallyEq.rfl)
    (by intro u _; rw [he]; exact EventuallyEq.rfl) k).2
  rw [constant_cost,d.zero_cost,mul_zero,add_zero,abs_of_pos (inv_pos.mpr loc.sp)] at h
  refine (d.mono y k true Prod.snd).trans (h.trans ?_)
  rw [projectionPrice,add_mul]
  refine add_le_add hr ?_
  have pp := level_pos loc.Ap
  have hp := loc.sp
  rw [inv_le_iff_one_le_mul₀ hp]
  calc
    (1:ℝ) = ((levelFloor T)^2)⁻¹ * (levelFloor T)^2 := (inv_mul_cancel₀ (by positivity)).symm
    _ ≤ ((levelFloor T)^2)⁻¹ * q^2 := by gcongr; exact location_lower loc
    _ = _ := by ring

def mixedPrice (C T : ℝ) (k : ℕ) :=
  17 * ((3:ℝ)^k * projectionPrice C T * Frame.invMajor 2 (scalePrice k) k)

theorem mixed_cost (loc : Location n p q T) (hJ : J i ≤ 4) (nn : ∀ u, 0 ≤ J u)
    (ha : 0 ≤ a) (au : a ≤ 34) (hr : |y.2| ≤ C*q)
    (hl : 1/2 ≤ c + a / Dsize n p * y.1 i) (hu : c + a / Dsize n p * y.1 i ≤ 2) (k : ℕ) :
    let d := frame q J nn
    let g := fittedScale i c a (Dsize n p)
    Dsize n p * d.cost y k true (fun z => a / Dsize n p / 2 * (z.2 * (g z)⁻¹)) ≤
      mixedPrice C T k * q := by
  let g := fittedScale i c a (Dsize n p)
  let d := frame q J nn
  let L := Dsize n p
  have lp : 0 < L := zero_lt_one.trans_le size_lb
  have fp := (by norm_num : (0:ℝ) < 1/2).trans_le (fitted_half hl)
  have hg := fitted_smooth ((by norm_num : (0:ℝ) < 1/2).trans_le hl)
  have ci : ContDiffAt ℝ ∞ g⁻¹ y := hg.inv fp.ne'
  let V : ((ι → ℝ) × ℝ) → ℝ := Prod.snd
  have cs : ContDiffAt ℝ ∞ V y := contDiffAt_snd
  have sinv := d.cost_inv y hg fp.ne' (fitted_inv hl) k true
    (fitted_cost hJ q nn size_lb ha au hl hu k)
  have lev := projection_cost loc hJ nn hr k
  have prod := (d.cost_prod y cs ci k true).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left lev (by positivity)) sinv (d.pos y k true g⁻¹)
      (mul_nonneg (by positivity) ((d.pos y k true Prod.snd).trans lev)))
  change L * d.cost y k true (fun z => a / L / 2 * (V * g⁻¹) z) ≤ _
  rw [scale_cost d y _ _ _ (show ContDiffAt ℝ ∞ (V * g⁻¹) y from cs.mul ci),
    ←mul_assoc,abs_of_nonneg (by positivity),←mul_div_assoc,mul_div_cancel₀ _ lp.ne']
  refine (mul_le_mul (show a / 2 ≤ 17 by linarith) prod (d.pos y k true _) (by norm_num)).trans_eq ?_
  unfold mixedPrice
  ring

end HD44.Six.Counts.SparseRank.TrialPoly
