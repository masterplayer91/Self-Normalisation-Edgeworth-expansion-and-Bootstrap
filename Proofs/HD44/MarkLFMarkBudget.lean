import HD44.MarkLFProjection
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

def radius (n p k : ℕ) (H : ℝ) := 1/(H*(k:ℝ)*eps n p)

theorem radius_pos (hp : 1 ≤ H) (ne : I.Nonempty) : 0 < radius n p I.card H := by
  have kp : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have e := eps_pos (n:=n) (p:=p)
  unfold radius
  exact div_pos zero_lt_one (mul_pos (mul_pos (zero_lt_one.trans_le hp) kp) e)

theorem radius_ratio (hp : 1 ≤ H) (ne : I.Nonempty) :
    radius n p I.card H * Fintype.card ι * mu n p * (H*((I.card:ℝ)*Dsize n p)) =
      Fintype.card ι := by
  have kp : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have h := zero_lt_one.trans_le hp
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have e := mu_pos (n:=n) (p:=p)
  have a : eps n p = mu n p*Dsize n p := by rw [eps,←mu_sq];ring
  rw [radius,a]
  field_simp
  ring

theorem scale_le (hp : 1 ≤ H) (ne : I.Nonempty)
    (len : (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p)) :
    radius n p I.card H * Fintype.card ι * mu n p ≤ 1 := by
  have kd := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ I.card by exact_mod_cast ne.card_pos)
    (size_lb (n:=n) (p:=p))
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hp kd))
  rw [radius_ratio hp ne,one_mul]
  exact len

theorem safe_marks (Y : Rows n p) (j : ι → Fin p × Fin p)
    (hp : 1 ≤ H) (ne : I.Nonempty)
    (len : (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p)) (i : Fin n) :
    markSize (headArr Y j) (radius n p I.card H) i ≤ 1 := by
  have s := sum_le_sum (s:=univ) fun r _ => head_cap Y j r i
  rw [sum_const,card_univ,nsmul_eq_mul] at s
  unfold markSize
  refine le_trans ?_ (scale_le hp ne len)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left s (radius_pos hp ne).le

theorem mark_energy (reg : Regular P M Y) (j : ι → Fin p × Fin p)
    (hp : 1 ≤ H) (ne : I.Nonempty)
    (len : (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p)) :
    let R := radius n p I.card H
    let b := markSize (headArr Y j) R
    (∑ i,b i ^2) ≤ (4+2*M)*Fintype.card ι ∧
    ((I.card:ℝ)*Dsize n p)*(∑ i,b i ^2) ≤ (4+2*M)*(Fintype.card ι:ℝ)^2 := by
  let r := radius n p I.card H
  let t := r*Fintype.card ι*mu n p
  have k : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
  have mn := reg.mn
  have e := mu_pos (n:=n) (p:=p)
  have rp : 0 < r := radius_pos hp ne
  have tp : 0 ≤ t := by unfold t;positivity
  have dt := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have kp := zero_lt_one.trans_le k
  have id : t*((I.card:ℝ)*Dsize n p) ≤ Fintype.card ι := by
    refine le_trans ?_ (radius_ratio (n:=n) (ι:=ι) hp ne).le
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hp) tp
  have a := head_energy reg j r
  rw [coreBound] at a
  have b : t*Dsize n p ≤ Fintype.card ι :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left dt.le k) tp).trans id
  constructor
  · refine a.trans ?_
    change t^2*((4+2*M)*Dsize n p) ≤ _
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul (show t ≤ 1 from scale_le hp ne len) b (by positivity) zero_le_one)
      (show 0 ≤ 4+2*M by positivity)]
  · refine (mul_le_mul_of_nonneg_left a (show 0 ≤ (I.card:ℝ)*Dsize n p by positivity)).trans ?_
    change _ * (t^2*((4+2*M)*Dsize n p)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul id b
      (by positivity) (Nat.cast_nonneg _)) (show 0 ≤ 4+2*M by positivity)]

end HD44.Six.MarkLF
