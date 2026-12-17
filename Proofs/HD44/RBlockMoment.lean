import HD44.RBlockDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
namespace Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
open scoped Classical
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T b r a : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y D : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}
variable {I : Finset (Fin p)} {x₀ : Arr p} {F : Mat p} {ρ K H : ℝ}
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {f g : V → ℝ}
variable {S₀ : Set (Vec n)} {E : V → Arr n}
open Tilt.Jet (Controlled)

open Tilt.Jet (momentCost momentCost_one moment_restricted moment_factor)
variable {c l : ℝ} {U : Fin p → Vec n}

def envelopeSum (I : Finset (Fin p)) (U : Fin p → Vec n) (z : Vec n) :=
  1 + ∑ i ∈ I,|dot (U i) z|^12

def envelopeRoot (I : Finset (Fin p)) (U : Fin p → Vec n) (z : Vec n) :=
  envelopeSum I U z ^ ((12:ℝ)⁻¹)

theorem envelope_root (I : Finset (Fin p)) (U : Fin p → Vec n) (z : Vec n) :
    1 ≤ envelopeRoot I U z ∧ (∀ i ∈ I,|dot (U i) z| ≤ envelopeRoot I U z) ∧
    envelopeRoot I U z ^ 12 = envelopeSum I U z := by
  have o : 1 ≤ envelopeSum I U z := le_add_of_nonneg_right (by positivity)
  have r : 1 ≤ envelopeRoot I U z := Real.one_le_rpow o (by norm_num)
  have e : envelopeRoot I U z ^ 12 = envelopeSum I U z := by
    rw [envelopeRoot,←Real.rpow_mul_natCast (zero_le_one.trans o)]
    norm_num
  refine ⟨r,?_,e⟩
  intro i hi
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (zero_le_one.trans r) (by decide : (12:ℕ) ≠ 0)).mp
  rw [e]
  exact (single_le_sum (f:=fun j => |dot (U j) z|^12) (fun _ _ => by positivity) hi).trans
    (le_add_of_nonneg_left zero_le_one)

theorem envelope_sum (cp : 0 < c) (cq : c ≤ q) (ne : I.Nonempty) (bn : 0 ≤ b) (ln : 0 ≤ l)
    (base : exp (-(l*I.card)*(1+q^2)) ≤ (freq n).real S₀)
    (size : ∀ i ∈ I,dot (U i) (U i) ≤ b/q^2) :
    IntegrableOn (envelopeSum I U) S₀ (freq n) ∧
    (∫ z in S₀,envelopeSum I U z ∂freq n) ≤
      (exp 1 * momentCost c b l)^I.card * (freq n).real S₀ := by
  have kp : 1 ≤ I.card := card_pos.mpr ne
  have kr : (1:ℝ) ≤ I.card := by exact_mod_cast kp
  have hi (i) (h : i ∈ I) := moment_restricted cp cq bn ln base
    ((size i h).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right bn kr) (sq_nonneg _)))
  have hs := integrable_finset_sum I (fun i h => (hi i h).1)
  have hc : Integrable (fun _ => (1:ℝ)) ((freq n).restrict S₀) := integrable_const _
  have sn : 0 ≤ (freq n).real S₀ := measureReal_nonneg
  let P := momentCost c b l ^ I.card
  have po : 1 ≤ P := one_le_pow₀ (momentCost_one ..)
  have hsum : (∫ z in S₀,∑ i ∈ I, |dot (U i) z|^12 ∂freq n) ≤
      I.card * (P * (freq n).real S₀) := by
    rw [integral_finset_sum _ (fun i h => (hi i h).1)]
    have a := (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + |Tilt.Jet.auxiliaryMoment|)).trans
      (moment_factor c b l kp)
    exact (sum_le_sum fun i h => (hi i h).2.trans (mul_le_mul_of_nonneg_right a sn)).trans_eq
      (by simp [P])
  refine ⟨hc.add hs,?_⟩
  unfold envelopeSum
  rw [integral_add hc hs,setIntegral_const,smul_eq_mul,mul_one,mul_pow,← Real.exp_nat_mul,mul_one]
  refine (add_le_add (le_mul_of_one_le_left sn po) hsum).trans ?_
  rw [← one_add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp I.card])
    (mul_nonneg (zero_le_one.trans po) sn)

end Counts.SparseRank.TrialPoly
end HD44.Six
