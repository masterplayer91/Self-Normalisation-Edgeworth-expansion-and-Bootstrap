import HD44.CubicSelection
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

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

def sizeCut (B T b ρ : ℝ) :=
  (exp (needSize b ρ T (coeff (large B T) (quota b ρ T B))) ^ 2)⁻¹
def strength (B T : ℝ) := 1+3*(large B T)^4
theorem large_ge (bn : 0 ≤ B) (tn : 0 ≤ T) : B ≤ large B T :=
  (limit_ge bn tn).trans (le_add_of_nonneg_right (by positivity))
theorem strength_pos (B T : ℝ) : 0 < strength B T := by unfold strength;positivity

include sc loc ss std mom in
theorem cubic_block (bp : 0 < b) (ru : ρ < 1)
    (small : goalRate n p < sizeCut B T b ρ)
    (lo : Dsize n p < |t|) (hi : |t| ≤ lastFrequency (goalRate n p / q))
    (i k : Fin n) (z : Vec p × Vec p) (eq : F j = d.face) (u : 2 ≤ A) :
    Nonempty (Block (tiltedRows P loc ss j i k z)
      (offset 1 s F j (frozen i k z)) (strength B T) A b ρ T t) := by
  have tp := zero_le_one.trans loc.Ap
  have bn := zero_lt_one.trans_le sc.one
  have lh := (bn.le.trans (large_ge bn.le tp))
  have hp := (quota_pos bp ru T bn).le
  have cn : 0 ≤ coeff (large B T) (quota b ρ T B) := by unfold coeff;positivity
  obtain ⟨S,fi,fk,_,_,paid⟩ := can_pay bp ru cn loc lo hi small i k
  refine ⟨⟨S,d.choices n S (quota b ρ T B),d.choices_m n S _,?_,?_,
    d.exceptional n B T,d.exceptional_m n B T,?_,
    splitCost n p S.card (coeff (large B T) (quota b ρ T B)),?_,paid⟩⟩
  · intro l hl
    rw [choices,if_pos hl]
    exact reject sc loc ss bp ru i k z l
  · intro l hl
    rw [choices,if_neg hl]
  · have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    exact (exception_cost sc loc ss std mom i k z).trans
      ((div_le_div_of_nonneg_right u (by positivity)).trans
        (div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ np (by decide))))
  · intro x hx
    exact d.expansion ss fi fk lh hp (widen sc tp) (base_frozen sc hx i k z) eq

end Cubic
end Osc
end HD44.Six
