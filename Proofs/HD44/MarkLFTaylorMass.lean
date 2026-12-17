import HD44.MarkLFNoiseTail
import HD44.IncidenceSum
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

variable {l : ℕ} {q : ι → ℕ}
abbrev wordSlots (q : ι → ℕ) (f : Fin l → ι) := (i : Fin l) × Fin (q (f i))
def place (j : ∀ i, Fin (q i) → Fin p × Fin p) (f : Fin l → ι) :
    wordSlots q f → Fin p × Fin p := fun s => j (f s.1) s.2

theorem word_size (h : ∀ i, q i ≤ 3) (f : Fin l → ι) : Fintype.card (wordSlots q f) ≤ 3*l := by
  unfold wordSlots
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (sum_le_sum (s:=univ) fun i _ => h (f i)).trans_eq (by simp [mul_comm])

theorem word_fee (Y : Rows n p) (j : ∀ i, Fin (q i) → Fin p × Fin p) (f : Fin l → ι) :
    labelFee Y (place j f) = ∑ i,labelFee Y (j (f i)) := by
  unfold labelFee place
  rw [Fintype.sum_sigma]

theorem add_prod {v : Fin l → ℝ} (vp : ∀ i, 0 ≤ v i) (S : Finset (Fin l)) :
    1+∑ i ∈ S,v i ≤ ∏ i ∈ S,(1+v i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (vp i)))
    linarith only [mul_nonneg (vp i) (sum_nonneg (s:=S) (fun j _ => vp j))]

theorem fee_sum {w v : ι → ℝ} (wp : ∀ i,0 ≤ w i) (vp : ∀ i,0 ≤ v i)
    (up : 0 < U) (eu : A ≤ U)
    (mass : ∑ i,w i ≤ H) (cost : ∑ i,w i * v i ≤ H*U) (l : ℕ) :
    ∑ f : Fin l → ι,(∏ i,w (f i))*(A+∑ i,v (f i)) ≤ (2*H)^l*U := by
  let b := fun i => w i*(1+v i/U)
  have bn (i) : 0 ≤ b i := mul_nonneg (wp i) (add_nonneg zero_le_one (div_nonneg (vp i) up.le))
  have m : ∑ i,b i ≤ 2*H := by
    simp only [b,mul_add,mul_one,←mul_div_assoc,sum_add_distrib,←sum_div]
    linarith [(div_le_iff₀ up).mpr cost]
  have h (f : Fin l → ι) : (∏ i,w (f i))*(A+∑ i,v (f i)) ≤ (∏ i,b (f i))*U := by
    unfold b
    rw [prod_mul_distrib,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => wp _)
    rw [←div_le_iff₀ up,add_div,Finset.sum_div]
    refine le_trans ?_ (add_prod (v:=fun i => v (f i)/U) (fun i => div_nonneg (vp _) up.le) univ)
    exact add_le_add (div_le_one_of_le₀ eu up.le) le_rfl
  refine (sum_le_sum (fun f _ => h f)).trans ?_
  rw [←sum_mul,←Fintype.prod_sum (fun (_ : Fin l) i => b i),prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun i _ => bn i) m _) up.le

theorem fee_nn (Y : Rows n p) (j : ι → Fin p × Fin p) : 0 ≤ labelFee Y j :=
  sum_nonneg fun _ _ => add_nonneg (cc_nn _ _) (cc_nn _ _)

end HD44.Six.MarkLF
