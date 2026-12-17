import HD44.PopRetSum
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}

def numerator (n : ℕ) (s z : Vec p) (X : Rows m p) :=
  ∑ i,∑ j,z j*((s j/√(n:ℝ))*clip n (X i) j)

theorem linear_total (n : ℕ) [NeZero n] (F : Fin p → Cubic p)
    (V : ∀ j, Fin (F j).count → ℝ) (s z : Vec p) (t : ℝ) (X : Rows m p) :
    ∑ i,rowPhase n F V s z t (X i) =
      t*(numerator n s z X - firstOrder n F V z X/√(Dsize n p)) := by
  simp only [rowPhase,mul_sub,sum_sub_distrib,←mul_sum,numerator]
  congr 2
  rw [sum_comm]
  unfold firstOrder
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,sum_comm]
  simp only [mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro r _
  simp only [gradW,changeBy,←mul_sum]
  ring

theorem contacts_total [NeZero m] (ine : I.Nonempty) (rx : ∀ i,X i ∈ retained n F I J)
    (V : ∀ j, Fin (F j).count → ℝ) (d z : Vec p) (t : ℝ) :
    (∑ i : Triple m,contact n F V I J (moveCost n p I.card m) d z t i X) =
      ↑(-cubicPart F (after n F V X) d/√(Dsize n p)) +
      ↑(-t*(cubicPart F (after n F V X) z-cubicPart F V z-firstOrder n F V z X)/√(Dsize n p))*Complex.I := by
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [contact,sum_add_distrib,←sum_mul,←Complex.ofReal_sum,←Finset.sum_div,
    sum_neg_distrib,←mul_sum]
  rw [real_total ine rx, mul_assoc (-t),imag_total ine rx]
  have q : ∀ u : ℝ, (m:ℝ)^3*u/(m^3*√(Dsize n p)) = u/√(Dsize n p) :=
    fun u => mul_div_mul_left _ _ (pow_ne_zero _ mp)
  rw [←mul_neg, q, mul_left_comm (-t),q]

/-- The conditional oscillatory transform with frozen base V. Only the
deterministic imaginary value of the frozen polynomial is subtracted. -/
def blockWave (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j,Fin (F j).count → ℝ)
    (s d z : Vec p) (t : ℝ) (X : Rows m p) : ℂ :=
  Complex.exp (↑(-cubicPart F (after n F V X) d/√(Dsize n p)) +
    ↑(t*(numerator n s z X-(cubicPart F (after n F V X) z-cubicPart F V z)/√(Dsize n p)))*Complex.I)

theorem packed_exact [NeZero m] (ine : I.Nonempty) (rx : ∀ i,X i ∈ retained n F I J)
    (V : ∀ j, Fin (F j).count → ℝ) (s d z : Vec p) (t : ℝ) :
    packed n F V I J (moveCost n p I.card m) s d z t X = blockWave n F V s d z t X := by
  unfold packed integrand wave blockWave
  rw [mul_one,←Complex.exp_sum,←Complex.exp_add,←sum_mul,←Complex.ofReal_sum,linear_total,
    contacts_total ine rx]
  congr 1
  push_cast
  ring

theorem active_integral [NeZero m] (bp : 0 < b) (ru : ρ < 1)
    (ine : I.Nonempty) (success : Successful P n F I J θ B H b ρ)
    (Q : RowLaw p) (eq : (Q:Measure (Vec p)) = goodLaw P n F I J θ)
    (jp : 0 < J) (bn : 0 ≤ B) (au : moveCost n p I.card m ≤ 1)
    (norm : ∀ j,(F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B)
    (ss : ∀ j, |s j| = 1) (hd : On r₀ I) (hz : On z I) (un : ∑ j,z j^2 = 1)
    (lo : 1 ≤ |t|) (hi : |t| * (√(Dsize n p))^9 ≤ H*(n:ℝ)^2) :
    ‖∫ X,blockWave n F V s r₀ z t X ∂sample Q m‖ ≤
      exp (-(m*(lossRate b ρ 1/8 * min 1 (t^2/n))) +
        intCost * price n p A B J (moveCost n p I.card m) r₀ z t) := by
  have h : ∀ᵐ x ∂(Q:Measure (Vec p)), x ∈ retained n F I J := by
    rw [eq]
    exact ae_cond_mem (retained_meas ..)
  have u : ∀ᵐ X ∂sample Q m,∀ i,X i ∈ retained n F I J :=
    ae_all_iff.mpr fun i => (sample_row_preserving Q i).quasiMeasurePreserving.ae h
  have pos : 0 ≤ moveCost n p I.card m :=
    mul_nonneg (Nat.cast_nonneg _) (scale_pos ine).le
  refine le_trans (le_of_eq (congrArg (fun q : ℂ => ‖q‖) (integral_congr_ae ?_)))
    (pack_decay bp ru success Q eq jp bn pos au norm base ss hd hz un lo hi)
  filter_upwards [u] with X hx
  exact (packed_exact ine hx V s r₀ z t).symm

end Osc.Retain
end HD44.Six
