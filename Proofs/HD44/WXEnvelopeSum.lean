import HD44.WXEnvelopeDef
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

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

abbrev RowIdx (I : Finset (Fin p)) (ι : Type) := Unit ⊕ ↥I ⊕ ι ⊕ ι

def rowEntry (Y : Rows n p) (I : Finset (Fin p)) (j : ι → Coord p) : RowIdx I ι → Fin n → ℝ
  | .inl _, _ => mu n p
  | .inr (.inl r), i => mu n p * |trim Y i r.1|
  | .inr (.inr (.inl b)), i => mu n p * |trim Y i (j b).1|
  | .inr (.inr (.inr b)), i => mu n p * |trim Y i (j b).2|

theorem rowEntry_nn (Y : Rows n p) (I : Finset (Fin p)) (j : ι → Coord p)
    (r : RowIdx I ι) (i : Fin n) : 0 ≤ rowEntry Y I j r i := by
  have mp := mu_pos (n:=n) (p:=p)
  rcases r with _ | r | b | b <;> simp only [rowEntry] <;> positivity

theorem rowEnvelope_sum (Y : Rows n p) (I : Finset (Fin p)) (j : ι → Coord p)
    (L H : ℝ) (i : Fin n) :
    rowEnvelope Y I j L H i = (100*(L+1+H)*(I.card:ℝ)) * ∑ r, rowEntry Y I j r i := by
  unfold rowEnvelope
  simp only [RowIdx,Fintype.sum_sum_type,Fintype.sum_unique,rowEntry]
  rw [sum_coe_sort I (fun r => mu n p * |trim Y i r|)]
  ring

theorem row_sum_max [Nonempty ι] (f : ι → ℝ) :
    ∃ r, ∑ i, f i ≤ (Fintype.card ι:ℝ) * f r := by
  obtain ⟨r,_,hr⟩ := exists_max_image univ f univ_nonempty
  refine ⟨r,(sum_le_sum (fun i hi => hr i hi)).trans_eq ?_⟩
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem row_power_sum [Nonempty ι] (f : ι → ℝ) (fn : ∀ r, 0 ≤ f r) (e : ℕ) :
    (∑ r, f r)^e ≤ (Fintype.card ι:ℝ)^e * ∑ r, f r^e := by
  obtain ⟨r,hr⟩ := row_sum_max f
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => fn _) hr e).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun t => f t ^ e)
    (fun t _ => pow_nonneg (fn t) _) (mem_univ r)) (by positivity)

theorem row_sum_bound [Nonempty ι] (f : ι → Fin n → ℝ) (fn : ∀ r i, 0 ≤ f r i)
    (sn : 0 ≤ A) (e d : ℕ) (h : ∀ r, (∑ i, f r i ^ e)^d ≤ B) :
    (∑ i, (A * ∑ r, f r i)^e)^d ≤
      (((A*(Fintype.card ι:ℝ))^e)*(Fintype.card ι:ℝ))^d * B := by
  obtain ⟨r,hr⟩ := row_sum_max (fun r => ∑ i, f r i ^ e)
  let m := (Fintype.card ι:ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hp : (∑ i, (A * ∑ r, f r i)^e) ≤ ((A*m)^e*m)*(∑ i, f r i ^ e) := by
    simp only [mul_pow,←mul_sum]
    rw [mul_assoc (_ * m^e),mul_assoc (A^e)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum (s:=(univ : Finset (Fin n))) (fun i _ => row_power_sum (fun r => f r i)
      (fun r => fn r i) e)).trans ?_
    rw [←mul_sum,sum_comm]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have pp : 0 ≤ ∑ i, (A * ∑ r, f r i)^e :=
    sum_nonneg fun i _ => pow_nonneg (mul_nonneg sn (sum_nonneg fun r _ => fn r i)) _
  refine (pow_le_pow_left₀ pp hp d).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (h r) (by positivity)

end HD44.Six.Counts.SparseRank.Tiles
