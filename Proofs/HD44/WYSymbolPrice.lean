import HD44.WXWords
import HD44.WXEnvelope
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

open Uniform.Cubic (select_abs)
open Tilt.Jet
variable {D h : ℝ} {a : Fin n → ℂ} {w : Vec n}

def symbolPrice (M κ : ℝ) := cumulantPrice (rowPrice M (spatialScale κ 1) 1)

theorem symbolPrice_one (M κ : ℝ) : 1 ≤ symbolPrice M κ :=
  cumulantPrice_one (rowPrice_one ..)

/-- The canonical tilt fallback is zero, which satisfies the same
support and energy bounds even outside the invertibility regime. -/
theorem tilt_control (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p) (κ : ℝ) (x : I → ℝ) :
    On (canonicalTilt Y I s κ x) I ∧
    ∑ j,(canonicalTilt Y I s κ x j)^2 ≤ (2/κ)^2 * ∑ j : I,x j^2 := by
  unfold canonicalTilt
  split_ifs with h
  · exact ⟨(h.choose_spec x).1,(h.choose_spec x).2.2⟩
  · constructor
    · exact fun j _ => rfl
    · simp only [ContinuousLinearMap.zero_apply,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,sum_const_zero]
      positivity

theorem cumulant_rescale (kp : 1 ≤ k) (h : ℝ) :
    cumulantPrice (h^3 * D^k) ≤ cumulantPrice D ^ k * h^6 := by
  have cost : 2*moveFourth+7 ≤ (2*moveFourth+7)^k :=
    le_self_pow₀ (by linarith [moveFourth_one]) (Nat.ne_of_gt kp)
  unfold cumulantPrice
  refine (mul_le_mul_of_nonneg_right cost (sq_nonneg (h^3*D^k))).trans_eq ?_
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm k 2]
  ring

theorem symbol_cauchy_bound (L : List (Fin n → ℂ))
    (hv : ν = W₁ ∨ ν = W₂) (dp : 1 ≤ D) (kp : 1 ≤ k) (up : ∀ i,0 < w i)
    (ax : ∀ i,4*‖a i‖ ≤ w i)
    (vy : ∀ z : Fin L.length → ℂ, (∀ l,‖z l‖ ≤ 1) →
      ∀ i,17*‖(∑ l,z l • L.get l) i‖ ≤ w i^2)
    (hh : 1 ≤ h) (hu : ∑ i,w i^3 ≤ h^3 * D^k) :
    ‖symbolValue (Wild45.raw ν 4) a L‖ ≤ cumulantPrice D ^ k * h^6 := by
  have d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=3) hh) (one_le_pow₀ (n:=k) dp)
  have zd (vs : List (Fin n → ℂ)) :
      Differentiable ℂ (vs.foldr symbolD (fun _ => (0:ℂ))) := by
    rw [word_zero]
    exact differentiable_const _
  have b := symbol_cauchy L (fittedCumulant_word_differentiable (Wild45.raw ν 4) a)
    zd (B:=exp (∑ i,a i^2/2).re * cumulantPrice (h^3*D^k)) (fun z hz => by
      rw [sub_zero]
      simpa only [pow_one] using cumulant_bound hv d (le_refl (1:ℕ)) up ax (vy z hz)
        (by simpa only [pow_one] using hu))
  rw [word_zero,sub_zero,fittedCumulant_fold,norm_mul,Complex.norm_exp] at b
  exact (le_of_mul_le_mul_left b (exp_pos _)).trans (cumulant_rescale kp h)

end HD44.Six.Counts.SparseRank.Tiles
