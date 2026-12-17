import HD44.MarkLFUniformFit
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

open Counts.SparseRank (fitLinear)

variable {c₀ g τ : ℝ}
def labelFee (Y : Rows n p) (j : ι → Fin p × Fin p) :=
  ∑ r,(columnCost Y (j r).1 + columnCost Y (j r).2)

theorem maximum_fee (reg : Regular P M Y) (j : ι → Fin p × Fin p)
    (deg : 4 ≤ Fintype.card ι) :
    ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ b^4 ≤ (4+2*M)^2*labelFee Y j ∧
      ∀ r,bigSquares Y (j r).1 ≤ b ∧ bigSquares Y (j r).2 ≤ b := by
  let B := fun r => max (bigSquares Y (j r).1) (bigSquares Y (j r).2)
  obtain ⟨u,_,m⟩ := exists_max_image univ B
    (show (univ : Finset ι).Nonempty from card_pos.mp (by rw [card_univ];omega))
  have e (i : Fin p) : bigSquares Y i ≤ 1 := by
    have v := (radius_small reg i).trans reg.width
    have cn := zero_le_one.trans (cm reg.mn)
    exact (le_add_of_nonneg_left (mul_nonneg cn eps_pos.le)).trans v
  have f (i : Fin p) : bigSquares Y i^4 ≤ (4+2*M)^2 * columnCost Y i := by
    have h := one_le_mul_of_one_le_of_one_le (size_lb (n:=n) (p:=p)) (one_le_pow₀ (n:=2) reg.lg)
    rw [show bigSquares Y i ^ 4 = bigSquares Y i * bigSquares Y i ^ 3 by ring]
    exact (mul_le_mul_of_nonneg_right ((e i).trans h)
      (pow_nonneg (big_nn Y i) 3)).trans (tail_bounds reg.reg reg.rs i).2
  refine ⟨B u,(big_nn Y _).trans (le_max_left ..),max_le (e _) (e _),?_,
    fun r => ⟨(le_max_left ..).trans (m r (mem_univ r)),(le_max_right ..).trans (m r (mem_univ r))⟩⟩
  have h := single_le_sum (s:=univ) (f:=fun r => columnCost Y (j r).1 + columnCost Y (j r).2)
    (fun _ _ => add_nonneg (cc_nn Y _) (cc_nn Y _)) (mem_univ u)
  unfold B
  rcases le_total (bigSquares Y (j u).1) (bigSquares Y (j u).2) with l|l
  · rw [max_eq_right l]
    exact (f _).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (cc_nn Y _)).trans h) (sq_nonneg _))
  · rw [max_eq_left l]
    exact (f _).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (cc_nn Y _)).trans h) (sq_nonneg _))

theorem maximum_cost (reg : Regular P M Y) (ne : I.Nonempty)
    (ord : (I.card:ℝ)^3 * eps n p ≤ 1) (j : ι → Fin p × Fin p)
    (deg : 4 ≤ Fintype.card ι) :
    ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ b^4 ≤ (I.card:ℝ)^4 * goalRate n p + (4+2*M)^2*labelFee Y j ∧
      (I.card:ℝ)*eps n p ≤ b ∧
      ∀ r,bigSquares Y (j r).1 ≤ b ∧ bigSquares Y (j r).2 ≤ b := by
  obtain ⟨a,ap,au,af,ac⟩ := maximum_fee reg j deg
  have ku : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
  have h := (mul_le_mul_of_nonneg_right (le_self_pow₀ ku (by decide : (3:ℕ) ≠ 0))
    (eps_pos (n:=n) (p:=p)).le).trans ord
  refine ⟨max ((I.card:ℝ)*eps n p) a,ap.trans (le_max_right ..),max_le h au,?_,
    le_max_left .., fun r => ⟨(ac r).1.trans (le_max_right ..),(ac r).2.trans (le_max_right ..)⟩⟩
  rcases le_total ((I.card:ℝ)*eps n p) a with l|l
  · rw [max_eq_right l]
    exact af.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) goal_pos.le))
  · rw [max_eq_left l,mul_pow,rate_eq]
    exact le_add_of_nonneg_right ((by positivity : 0 ≤ a^4).trans af)

end HD44.Six.MarkLF
