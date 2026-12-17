import HD44.BlockScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

def splitCost (n p m : ℕ) (C : ℝ) :=
  C * ((spanSize n p m)^2 + (spanSize n p m)^3) / √(Dsize n p)

def needSize (b ρ T C : ℝ) := max (mult b ρ T+2)
  ((intCost * C * (1+mult b ρ T) * (mult b ρ T)^2 * bandPrice T)^2)

theorem interaction_bill (loc : Location n p q T) (lo : Dsize n p < |t|)
    (hi : |t| ≤ lastFrequency (goalRate n p / q)) (cn : 0 ≤ C)
    (z : (m:ℝ)*frac n t ≤ A*Dsize n p)
    (big : (intCost*C*(1+A)*A^2*bandPrice T)^2 ≤ Dsize n p) :
    intCost * (|t| * splitCost n p m C) ≤ Dsize n p := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have ip : 0 ≤ intCost := by unfold intCost;positivity
  obtain ⟨ca,ct⟩ := span_bounds loc lo hi z
  have u : 0 ≤ spanSize n p m := by unfold spanSize;positivity
  have an := u.trans ca
  have r : (spanSize n p m)^2 + (spanSize n p m)^3 ≤
      (1+A)*((spanSize n p m)^2) := by
    linarith only [mul_le_mul_of_nonneg_right ca (sq_nonneg (spanSize n p m))]
  rw [splitCost,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ intCost * |t| * C by positivity),
    mul_le_mul_of_nonneg_left ct (show 0 ≤ intCost * C * (1+A) by positivity),
    mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le big) dp.le]

theorem can_pay (bp : 0 < b) (ru : ρ < 1) (cn : 0 ≤ C) (loc : Location n p q T)
    (lo : Dsize n p < |t|) (hi : |t| ≤ lastFrequency (goalRate n p / q))
    (small : goalRate n p < (exp (needSize b ρ T C) ^ 2)⁻¹) (i k : Fin n) :
    ∃ S : Finset (Fin n), i ∉ S ∧ k ∉ S ∧
      S.card = blockLength n p b ρ T t ∧
      spanSize n p S.card ≤ mult b ρ T ∧
      intCost * (|t| * splitCost n p S.card C) + 2*Dsize n p ≤
        speedAt n b ρ T t/4 * S.card := by
  obtain ⟨u,v⟩ := max_le_iff.mp (size_of_rate small)
  obtain ⟨S,fi,fk,e⟩ := choose_block bp ru loc.small lo u i k
  obtain ⟨a,b'⟩ := length_bounds (T:=T) bp ru loc.small lo
  refine ⟨S,fi,fk,e,?_⟩
  rw [e]
  exact ⟨(span_bounds loc lo hi b').1, by
    linarith only [a,interaction_bill loc lo hi cn b' v,size_lb (n:=n) (p:=p)]⟩
end Osc
end HD44.Six
