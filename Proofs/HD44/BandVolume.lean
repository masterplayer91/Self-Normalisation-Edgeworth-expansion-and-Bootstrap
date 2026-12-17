import HD44.SignedFrequency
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

/-- Extend block frequencies by zero. -/
def extendI (I : Finset (Fin p)) (v : I → ℝ) : Vec p :=
  fun j => if h : j ∈ I then v ⟨j,h⟩ else 0
def len (I : Finset (Fin p)) (v : I → ℝ) := √(∑ j,extendI I v j ^ 2)

def band (n : ℕ) (I : Finset (Fin p)) (c₀ H₁ : ℝ) :=
  {v : I → ℝ | c₀*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ len I v ∧
    len I v * (√(I.card:ℝ))^198*(√(Dsize n p))^9 ≤ H₁*(n:ℝ)^2}

theorem band_len (ine : I.Nonempty) (cp : 0 < c₀)
    {v : I → ℝ} (hv : v ∈ band n I c₀ H₁) :
    0 < len I v ∧ len I v ≤ H₁*(n:ℝ)^2 := by
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have du := size_lb (n:=n) (p:=p)
  have lp : 0 < len I v :=
    lt_of_lt_of_le (by have ku' : 0 < (I.card:ℝ) := by linarith
                       have du' : 0 < Dsize n p := by linarith
                       positivity) hv.1
  have a := le_mul_of_one_le_right lp.le (one_le_pow₀ (Real.one_le_sqrt.mpr ku) (n:=198))
  exact ⟨lp,(a.trans (le_mul_of_one_le_right (lp.le.trans a)
    (one_le_pow₀ (Real.one_le_sqrt.mpr du)))).trans hv.2⟩

theorem cube_side (hn : 0 ≤ H₁) : 2*H₁*(n:ℝ)^2 ≤ exp ((2*H₁+2)*Dsize n p) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have a : log n ≤ Dsize n p := by unfold Dsize;linarith [Real.log_nonneg pp]
  have b : 2*H₁ ≤ exp (2*H₁*Dsize n p) := by
    linarith [Real.add_one_le_exp (2*H₁*Dsize n p),
      le_mul_of_one_le_right (show 0 ≤ 2*H₁ by positivity) (size_lb (n:=n) (p:=p))]
  rw [add_mul,exp_add]
  refine mul_le_mul b ?_ (sq_nonneg _) (exp_pos _).le
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  norm_num
  linarith

theorem band_volume (ine : I.Nonempty) (cp : 0 < c₀) (hn : 0 ≤ H₁) :
    volume (band n I c₀ H₁) < ⊤ ∧
    volume.real (band n I c₀ H₁) ≤ exp ((2*H₁+2)*((I.card:ℝ)*Dsize n p)) := by
  let r := H₁*(n:ℝ)^2
  let z : I → ℝ := fun _ => r
  have rn : 0 ≤ r := by unfold r;positivity
  have sub : band n I c₀ H₁ ⊆ Set.Icc (-z) z := by
    intro v hv
    have h (i : I) : |v i| ≤ r := by
      refine le_trans ?_ (band_len ine cp hv).2
      apply Real.le_sqrt_of_sq_le
      have l := single_le_sum (f:=fun j => extendI I v j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i.val)
      simpa [sq_abs,extendI,i.property] using l
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  have fin : volume (Set.Icc (-z) z) < ⊤ := isCompact_Icc.measure_lt_top
  refine ⟨lt_of_le_of_lt (measure_mono sub) fin,(measureReal_mono sub fin.ne).trans ?_⟩
  rw [Measure.real,Real.volume_Icc_pi_toReal (show -z ≤ z from fun i => neg_le_self rn)]
  simp only [z,Pi.neg_apply,sub_neg_eq_add,prod_const,card_univ,Fintype.card_coe]
  rw [show (2*H₁+2)*((I.card:ℝ)*Dsize n p) = I.card*((2*H₁+2)*Dsize n p) by ring,
      exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((show r+r = 2*H₁*(n:ℝ)^2 by unfold r;ring).trans_le (cube_side hn)) _

end Cubic
end Uniform
end HD44.Six
