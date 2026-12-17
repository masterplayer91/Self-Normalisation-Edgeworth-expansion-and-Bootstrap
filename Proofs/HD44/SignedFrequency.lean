import HD44.FaceWave
import HD44.GuardChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

def faceBill (C L : ℝ) := C*(L+1)*(51+256)^3

theorem signed_high {τ : ℝ}
    (high : High M κ C c₀ H₁ (faceBill C L) ((U+1)*L) G τ ν)
    (rate : goalRate n p < τ) (reg : Regular P M Y) (law : spectralBounds P κ U)
    (cn : 0 < C) (cp : 0 < c₀) (ln : 0 ≤ L) (un : 0 ≤ U)
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    (ss : ∀ j, |s j| = 1) (hd : On d I) (unit : ∑ j, d j^2 = 1) (ht : On θ I)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (lo : c₀*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ y)
    (hi : y*(√(I.card:ℝ))^198*(√(Dsize n p))^9 ≤ H₁*(n:ℝ)^2)
    (l : Labels ι p) (ca : ∀ j, ∑ i, |a j i| ≤ C) :
    ‖faceWave Y l a s θ d y ν‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have xp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have yn : 0 ≤ y := le_trans (by positivity) lo
  rw [face_identity]
  refine high n p rate P U Y reg law I ine io _ _ (sign_on s hd) ((sign_norm ss d).trans unit)
    (sign_on s ht) ?_ y lo hi ι l _ _ ?_ ?_
  · rw [sign_norm ss,mul_assoc]
    exact mul_le_mul_of_nonneg_left tp (by positivity)
  · exact (contract_le ca yn xp d).trans (mul_le_mul_of_nonneg_left (l1_dir hd unit) (by positivity))
  · have h := (contract_le ca zero_le_one xp θ).trans
      (mul_le_mul_of_nonneg_left (l1_tilt ht tp ln) (by positivity))
    have h' : (∑ i,|contract a θ 1 (√(Dsize n p)) i|) ≤ C*(L+1)*I.card := by
      apply le_of_mul_le_mul_right _ xp
      exact h.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ (51+256)^3)).trans_eq
      (by unfold faceBill;ring)

theorem uniform_faces (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (ln : 0 ≤ L) (un : 0 ≤ U) (gn : 0 ≤ G) (H₁ : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ U → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ (I : Finset (Fin p)), I.Nonempty → I.card ≤ order n p →
    ∀ (s θ d : Vec p), (∀ j, |s j| = 1) → On d I → ∑ j, d j^2 = 1 → On θ I →
      ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
    ∀ y : ℝ, c₀*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ y →
      y*(√(I.card:ℝ))^198*(√(Dsize n p))^9 ≤ H₁*(n:ℝ)^2 →
    ∀ (ι : Type) [Fintype ι] (l : Labels ι p) (a : Fin p → ι → ℝ),
      (∀ j, ∑ i, |a j i| ≤ C) →
      ‖faceWave Y l a s θ d y ν‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨τ,tp,h⟩ := uniform_high_frequency mn kp cn cp
    (show 0 ≤ faceBill C L by unfold faceBill;positivity)
    (show 0 ≤ (U+1)*L by positivity) gn H₁
  refine ⟨min τ (Mill.limit 1 M U),lt_min tp (Mill.limit_pos _ _ _ mn),?_⟩
  intro n p hn hp rate P Y std law des ν hv I ine io s θ d ss hd unit ht til y lo hi ι inst l a ca
  obtain ⟨r1,r2⟩ := lt_min_iff.mp rate
  have reg := reg_of_limit mn zero_lt_one std r2 des
  exact signed_high (h ν hv) r1 reg law cn cp ln un ine io ss hd unit ht til lo hi l ca

end Cubic
end Uniform
end HD44.Six
