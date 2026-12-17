import HD44.PopRetFreeze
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


def envelope (A B J L : ℝ) (k : ℕ) := exp ((L+1)*k*(3*major A B J))

theorem from_bill (an : 0 ≤ A) (bn : 0 ≤ B) (jp : 0 < J) (ln : 0 ≤ L)
    (hd : On r₀ I) (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (bill : |cubicPart F (after n F V X) r₀| ≤ (∑ j,|r₀ j|) * (3*major A B J))
    (s z : Vec p) (t : ℝ) :
    ‖blockWave n F V s r₀ z t X‖ ≤ envelope A B J L I.card := by
  have xp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have h := mul_le_mul_of_nonneg_right (Uniform.Cubic.l1_tilt hd tr ln)
    (show 0 ≤ 3*major A B J by unfold major; positivity)
  rw [blockWave,envelope,Complex.norm_exp,Real.exp_le_exp,Complex.add_re,Complex.mul_I_re,
    Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,div_le_iff₀ xp]
  exact (neg_le_abs _).trans (bill.trans (h.trans_eq (by ring)))

theorem chart_bound (bn : 0 ≤ B) (jp : 0 < J) (ln : 0 ≤ L)
    (norm : ∀ j,(F j).Normalized n P A)
    (hd : On r₀ I) (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (chart : ∀ j i,|after n F V X j i| ≤ B)
    (s z : Vec p) (t : ℝ) :
    ‖blockWave n F V s r₀ z t X‖ ≤ envelope A B J L I.card := by
  have h := blend_bill (n:=n) (I:=I) jp bn zero_le_one
    (show (1:ℝ) ≤ 3 by norm_num) (le_refl (0:ℝ)) zero_le_one norm chart (0 : Vec p)
  refine from_bill (zero_le_one.trans (norm 0).one) bn jp ln hd tr ?_ s z t
  simpa [tri,blend,cubicPart,pow_succ,mul_assoc] using tri_price hd h h h

theorem active_bound [NeZero m] (bn : 0 ≤ B) (jp : 0 < J) (ln : 0 ≤ L)
    (norm : ∀ j,(F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B)
    (hd : On r₀ I) (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ine : I.Nonempty) (rx : ∀ i,X i ∈ retained n F I J)
    (au : moveCost n p I.card m ≤ 1) (s z : Vec p) (t : ℝ) :
    ‖blockWave n F V s r₀ z t X‖ ≤ envelope A B J L I.card := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have an : 0 ≤ moveCost n p I.card m :=
    mul_nonneg (Nat.cast_nonneg _) (scale_pos ine).le
  have h (i : Fin m) := blend_bill (n:=n) (I:=I) jp bn zero_le_one
    (show (1:ℝ) ≤ 3 by norm_num) an au norm base (X i)
  refine from_bill (zero_le_one.trans (norm 0).one) bn jp ln hd tr ?_ s z t
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^3 by positivity)
  rw [←abs_of_pos (show 0 < (m:ℝ)^3 by positivity),←abs_mul,←real_total ine rx]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) (fun i : Triple m => fun _ =>
    tri_price hd (h i.1) (h i.2.1) (h i.2.2))).trans
  simp only [sum_const,card_univ,Triple,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,abs_of_pos (by positivity : 0 < (m:ℝ)^3)]
  exact le_of_eq (by ring)

end Osc.Retain
end HD44.Six
