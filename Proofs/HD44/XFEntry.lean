import HD44.XFWeights
import HD44.XFMass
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

theorem sum_one {α : Type} [Fintype α] (b : (Fin 1 → α) → ℝ) :
    ∑ t,b t = ∑ i,b ![i] := by
  rw [←(Equiv.funUnique (Fin 1) α).symm.sum_comp b]
  apply sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j
  rfl

theorem sum_two {α : Type} [Fintype α] (b : (Fin 2 → α) → ℝ) :
    ∑ t,b t = ∑ i,∑ j,b ![i,j] := by
  have h := (finTwoArrowEquiv α).symm.sum_comp b
  rw [Fintype.sum_prod_type] at h
  exact h.symm

def applyVec (θ d : Vec p) (x : Vec p) : ℂ :=
  -(∑ j, Uniform.Cubic.pair (θ j) (d j) * (x j:ℂ))

lemma apply_sub (θ d x y : Vec p) :
    applyVec θ d x - applyVec θ d y = applyVec θ d (fun j => x j-y j) := by
  simp only [applyVec,Complex.ofReal_sub,mul_sub,sum_sub_distrib]
  ring

theorem one_form (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (θ d : Vec p)
    (u : Fin 1 → Slot p) :
    faceCoef P n q a θ d (.inl u) = applyVec θ d
      (fun j => entryD (movingFace P n q a j) 0 1 u) := by
  have h : √(Dsize n p) ≠ 0 := (sqrt_pos.mpr (zero_lt_one.trans_le size_lb)).ne'
  simp only [faceCoef,MarkLF.faceCoef,contract,jets,Uniform.Cubic.pair,applyVec,
    ←mul_div_assoc,←sum_div,mul_left_comm _ (√(Dsize n p)),←mul_sum]
  simp only [←mul_assoc,neg_mul,one_div,inv_mul_cancel₀ h,one_mul,Complex.ofReal_neg,
    Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_mul]
  simp only [add_mul,sum_add_distrib,mul_right_comm _ Complex.I,←sum_mul]
  ring_nf
  simp only [Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_mul]

theorem two_form (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (θ d : Vec p)
    (u : Fin 2 → Slot p) :
    faceCoef P n q a θ d (.inr (.inl u)) = applyVec θ d
      (fun j => entryD (movingFace P n q a j) 0 2 u)/2 := by
  have h : √(Dsize n p) ≠ 0 := (sqrt_pos.mpr (zero_lt_one.trans_le size_lb)).ne'
  simp only [faceCoef,MarkLF.faceCoef,contract,jets,Uniform.Cubic.pair,applyVec,
    ←mul_div_assoc,←sum_div,mul_left_comm _ (√(Dsize n p)),←mul_sum]
  simp only [←mul_assoc,neg_mul,one_div,inv_mul_cancel₀ h,one_mul,Complex.ofReal_neg,
    Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_mul]
  simp only [add_mul,sum_add_distrib,mul_right_comm _ Complex.I,←sum_mul]
  ring_nf
  simp only [Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_mul]

theorem pair_sum (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ln : 0 ≤ L) (hn : 0 ≤ H)
    (hv : v ∈ TrialPoly.innerBall n I H) :
    (∑ j, ‖Uniform.Cubic.pair (θ j) (extendI I v j)‖) ≤
      (L+1+H)*I.card*√(Dsize n p) := by
  have u (j : Fin p) : ‖Uniform.Cubic.pair (θ j) (extendI I v j)‖ ≤
      |θ j| + |extendI I v j| := by
    unfold Uniform.Cubic.pair
    exact (norm_add_le ..).trans_eq (by simp)
  refine (sum_le_sum (fun j _ => u j)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (l1_tilt ht tp ln) (l1_freq hn (v:=v) hv)).trans_eq (by ring)

theorem apply_mass {ι : Type} [Fintype ι] (r : ι → Vec p)
    (h : (∑ j, ‖Uniform.Cubic.pair (θ j) (d j)‖) ≤ A*√(Dsize n p))
    (hr : ∀ j, √(Dsize n p) * (∑ i, |r i j|) ≤ B)
    (_an : 0 ≤ A) (bn : 0 ≤ B) :
    (∑ i, ‖applyVec θ d (r i)‖) ≤ A*B := by
  have xp := sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have bound (i : ι) : ‖applyVec θ d (r i)‖ ≤
      ∑ j, ‖Uniform.Cubic.pair (θ j) (d j)‖ * |r i j| := by
    rw [applyVec,norm_neg]
    exact (norm_sum_le ..).trans_eq (by simp)
  refine (sum_le_sum (fun i _ => bound i)).trans ?_
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ xp
  rw [mul_sum]
  refine le_trans ?_ (show (∑ j, ‖Uniform.Cubic.pair (θ j) (d j)‖*B) ≤ _ from ?_)
  · apply sum_le_sum
    intro j _
    rw [←mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr j) (norm_nonneg _)
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right h bn).trans_eq (by ring)

end Annulus
end HD44.Six.Counts.SparseRank.Pop
