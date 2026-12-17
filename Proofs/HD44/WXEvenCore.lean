import HD44.WLower
import HD44.WCoreTaylor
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
variable {P : RowLaw p} {M κ K L H g τ : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}

open Uniform.Cubic (sign_norm sign_on)
open TrialPoly (Coord)
open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ι : Type} [Fintype ι]
namespace NoiseDecay

theorem polar (ne : I.Nonempty) (v : I → ℝ) :
    ∃ d : Vec p, On d I ∧ (∑ i,d i^2 = 1) ∧ ∀ i, len I v * d i = extendI I v i := by
  by_cases hz : len I v = 0
  · obtain ⟨i,hi⟩ := ne
    let d : Vec p := fun j => if j = i then 1 else 0
    refine ⟨d,?_,?_,?_⟩
    · intro j hj
      simp [d,show j ≠ i from fun e => hj (e.symm ▸ hi)]
    · simp [d,ite_pow]
    · intro j
      simpa [hz] using len_direction I v j
  · let d := fun j => extendI I v j / len I v
    refine ⟨d,?_,?_,len_direction I v⟩
    · intro j hj
      simp [d,extendI,hj]
    · simp only [d,div_pow,←Finset.sum_div]
      have h : (len I v)^2 = ∑ j,extendI I v j^2 := Real.sq_sqrt (by positivity)
      rw [←h,div_self (pow_ne_zero _ hz)]

def bound (M K L : ℝ) :=
  exp (MarkLF.kPrice M L) * (1+MarkLF.factorPrice 3 M K L)^3

theorem signed_word (fitted : MarkLF.Fitted M κ K L 3 H g τ) (rate : goalRate n p < τ)
    (hn : 0 ≤ H) (reg : Correction.Regular P M Y) (std : standardRows P)
    (law : spectralBounds P κ K) (hv : ν = W₁ ∨ ν = W₂)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (ord : (I.card:ℝ)^3 * eps n p ≤ 1)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ss : ∀ j, |s j| = 1) {v : I → ℝ} (vmem : v ∈ innerBall n I H)
    (j : ι → Coord p) (hc : Fintype.card ι < 4) :
    ‖∫ w, MarkLF.noiseBlock Y (signDir s θ) (signDir s (extendI I v)) 1 j w ∂sample ν n‖ ≤
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2) * bound M K L ^ I.card := by
  obtain ⟨d,hd,unit,eq⟩ := polar ne v
  have ye (w : Vec n) : len I v * (∑ i,signDir s d i * fitLinear Y i w) =
      1 * (∑ i,signDir s (extendI I v) i * fitLinear Y i w) := by
    rw [one_mul,mul_sum]
    simp only [signDir,←mul_assoc,eq]
  have lo : |len I v| ≤ H*√(I.card:ℝ)*(√(Dsize n p))^3 := by
    rw [abs_of_nonneg (show 0 ≤ len I v from sqrt_nonneg _)]
    have h : 1 ≤ √(Dsize n p) := Real.one_le_sqrt.mpr size_lb
    have yb : len I v ≤ H*√(I.card:ℝ)*√(Dsize n p) := vmem
    exact yb.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by positivity))
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have hc' : Fintype.card ι ≤ 3 := by omega
  have size : (Fintype.card ι:ℝ) ≤ 3*((I.card:ℝ)*Dsize n p) :=
    (show (Fintype.card ι:ℝ) ≤ 3 by exact_mod_cast hc').trans
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le ku size_lb))
  have h := MarkLF.noise_all fitted rate (by norm_num) reg std law hv ne io ord
    (sign_on s ht) (by rw [sign_norm ss];exact tp) (sign_on s hd) ((sign_norm ss d).trans unit)
    lo j size
  simp only [MarkLF.noiseBlock,ye] at h ⊢
  refine h.trans ?_
  have fp : 0 ≤ MarkLF.factorPrice 3 M K L := by unfold MarkLF.factorPrice; positivity
  rw [bound,mul_pow,exp_add,mul_assoc,←exp_nat_mul,mul_comm (I.card:ℝ)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (exp_pos _).le
  exact (pow_le_pow_left₀ fp (le_add_of_nonneg_left zero_le_one) _).trans
    ((pow_le_pow_right₀ (le_add_of_nonneg_right fp) hc').trans
      (le_self_pow₀ (one_le_pow₀ (le_add_of_nonneg_right fp)) ne.card_pos.ne'))

end NoiseDecay

end HD44.Six.Counts.SparseRank.Tiles
