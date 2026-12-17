import HD44.XFPoint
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

theorem exp_two (mp : 1 ≤ m) (E : ℝ) :
    exp (-(E+1)*m)+exp (-(E+1)*m) ≤ exp (-E*m) := by
  rw [←two_mul,show -E*m=m+(-(E+1)*m) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [mp,add_one_le_exp m]) (exp_nonneg _)

theorem compare (P : RowLaw p) (θ d : Vec p)
    (up : 3 ≤ U) (en : 0 ≤ B) (mp : 1 ≤ m)
    (dn : 0 ≤ δ) (ds : δ * (scale U^3 * 6) ≤ 1)
    (dr : δ * (1+4*radius B)^3 ≤ exp (-(B+2)))
    (mass : ∑ i,‖w i‖ ≤ δ*m) {l : ℕ} (nl : m ≤ l) (cl : (l:ℝ) ≤ (U+2)*m)
    (md : MeasurableSet D) (xr : ∀ X ∈ D,(polyPart P w X).re ≤ m)
    (bp : (∫ X : Rows n p, pot P m θ X ∂sample P n) ≤ exp (C*m))
    (price : E+1+C ≤ B) (rare : (sample P n).real Dᶜ ≤ exp (-G*m))
    (gp : E+1+radius B ≤ G) :
    ‖(∫ X in D,rawWave P n θ d X * Complex.exp (polyPart P w X) ∂sample P n)
      - finiteWave P n θ d w l‖ ≤ exp (-E*m) := by
  have bw := wave_bd P n θ d
  have b := part_bdd P n w
  have ii := ((bw.mul b.ex).int (sample P n)).indicator md
  have it := (bw.mul (partial_bdd b l)).int (sample P n)
  have ia := ((pot_bd P n m θ).int (sample P n)).const_mul (exp (-B*m))
  have ib := (integrable_const (μ:=sample P n) (exp (radius B*m))).indicator md.compl
  rw [←finite_avg,←integral_indicator md,←integral_sub ii it]
  refine (norm_integral_le_of_norm_le (ia.add ib) (ae_of_all _ (fun X =>
    compare_point P X θ d up en mp dn ds dr mass nl cl (xr X)))).trans ?_
  rw [integral_add' ia ib,integral_const_mul,integral_indicator md.compl,setIntegral_const,smul_eq_mul]
  refine le_trans ?_ (exp_two mp E)
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left bp (exp_nonneg _)).trans ?_
    rw [←exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right price (zero_le_one.trans mp)]
  · refine (mul_le_mul_of_nonneg_right rare (exp_nonneg _)).trans ?_
    rw [←exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right gp (zero_le_one.trans mp)]

theorem cutoff_le (up : 3 ≤ U) (ne : I.Nonempty) :
    let m := (I.card:ℝ)*Dsize n p
    m ≤ (MarkLF.cutoff U I n:ℝ) ∧ (MarkLF.cutoff U I n:ℝ) ≤ (U+2)*m := by
  intro m
  have mp : 1 ≤ m :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast ne.card_pos) size_lb
  constructor
  · have z := (le_mul_of_one_le_left (zero_le_one.trans mp)
      (by linarith : 1 ≤ U)).trans (Nat.le_ceil _)
    unfold MarkLF.cutoff
    push_cast
    exact z.trans (le_add_of_nonneg_right zero_le_one)
  · unfold m
    linarith only [(MarkLF.cutoff_sizes (n:=n) up ne).2]

end Annulus
end HD44.Six.Counts.SparseRank.Pop
