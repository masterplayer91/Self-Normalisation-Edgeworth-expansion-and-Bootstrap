import HD44.RScoreAll
import HD44.RLevelFaceCharge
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

open Tilt.Jet

theorem block_payments (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (cl : closeGram P M 4 D) (pa : padded η t) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) {W : Weights p C}
    (we : W.w = invoice F q A) :
    BlockSum D q t B W (Counts.price K T (B*fittedBase M T κ)+1) := by
  intro j a ha hw
  have fn := zero_le_one.trans (fittedBase_one kp (zero_le_one.trans loc.Ap) M)
  have an := mul_nonneg bn fn
  have pn : ∀ i, 0 ≤ pulse j a i := by intro i; unfold pulse;split <;> simp [ha]
  have dual : ∑ i,incidenceCost F q (B*fittedBase M T κ) i * pulse j a i ≤ 1 := by
    simpa [pulse,mul_comm] using
      (mul_le_mul_of_nonneg_left (invoice_incidence an ap ba we j) ha).trans hw
  refine le_trans ?_ (Tilt.Jet.face_sum ku law fac loc an pn dual)
  apply sum_le_sum
  intro k hk
  apply sum_le_sum
  intro I hi
  have lim := (mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))
  have ch := (cut_diagonal mn ep kp ku law fac loc lo rs cl pa).2.2 I lim
  unfold blockCharge Tilt.Jet.face
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (sum_nonneg fun i _ => pn i))
  refine (mul_le_mul_of_nonneg_left ch (pow_nonneg bn _)).trans_eq ?_
  simp only [cover,mul_pow,mul_assoc]

end Counts.SparseRank.TrialPoly
end HD44.Six
