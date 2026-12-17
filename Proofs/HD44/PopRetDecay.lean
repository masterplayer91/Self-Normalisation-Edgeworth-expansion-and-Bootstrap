import HD44.PopRetCharge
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


theorem total_toll (an : 0 ≤ A) (bn : 0 ≤ B) (jp : 0 < J) (ln : 0 ≤ L)
    (hd : On r₀ I) (hz : On z I) (un : ∑ j,z j^2 = 1)
    (tp : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (mv : |t| * a^2 * √(I.card:ℝ) ≤ charge C c H*I.card*√(Dsize n p))
    (cut : toll C c H A B J L ≤ Dsize n p) :
    intCost * price n p A B J a r₀ z t ≤ I.card*Dsize n p := by
  have l := Uniform.Cubic.l1_tilt hd tp ln
  have lz := (mul_le_mul_of_nonneg_left (l1 hz un)
    (show 0 ≤ |t| * a^2 by positivity)).trans mv
  have cost := mul_le_mul_of_nonneg_right (add_le_add l lz)
    (show 0 ≤ 3*major A B J by unfold major;positivity)
  have xp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have base := (div_le_iff₀ xp).mpr (show _ ≤
    ((L+1+charge C c H)*(3*major A B J)*I.card)*√(Dsize n p) from
      cost.trans_eq (by ring))
  unfold price
  refine (mul_le_mul_of_nonneg_left base (show 0 ≤ intCost by unfold intCost;positivity)).trans ?_
  unfold toll at cut
  linarith only [mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg (α:=ℝ) I.card)]

theorem block_decay [NeZero m] (law : Laws P M κ K b ρ)
    (norm : ∀ j,(F j).Normalized n P A)
    (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (ln : 0 ≤ L) (ine : I.Nonempty) (io : I.card ≤ order n p)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (eq : J = retainPrice (Cubic.normCost A M) b ρ)
    (rs : goalRate n p < cutoffRate M A B H b ρ L J)
    (Q : RowLaw p) (qe : (Q:Measure (Vec p)) = goodLaw P n F I J θ)
    (bn : 0 ≤ B) (base : ∀ j i,|V j i| ≤ B)
    (ss : ∀ j, |s j| = 1) (hd : On r₀ I) (hz : On z I) (un : ∑ j,z j^2 = 1)
    (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (cp : 0 < c) (cn : 0 ≤ C) (uc : G+1 ≤ C/4*(lossRate b ρ 1/8))
    (kx : (I.card:ℝ) ≤ Dsize n p)
    (cut : C ≤ c^2*√(Dsize n p)) (size : C*(I.card:ℝ)^3*Dsize n p^2 ≤ n)
    (bill : toll C c H A B J L ≤ Dsize n p)
    (tl : 1 ≤ |t|) (lo : c*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ |t|)
    (hi : |t| * (√(I.card:ℝ))^7*(√(Dsize n p))^9 ≤ H*(n:ℝ)^2)
    (en : C/4*I.card*Dsize n p ≤ (m:ℝ)*min 1 (t^2/n))
    (rows : (m:ℝ)*min 1 (t^2/n) ≤ C*I.card*Dsize n p) :
    ‖∫ X,blockWave n F V s r₀ z t X ∂sample Q m‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have suc := phase_success law norm mn hn bp ru ln ine io ht tp eq rs
  obtain ⟨a1,a2⟩ := motion cp cn hn kp kx cut size lo hi rows
  have jp : 0 < J := eq.symm ▸ retainPrice_pos bp ru _
  have an : 0 ≤ A := zero_le_one.trans (norm 0).one
  have tc := total_toll an bn jp ln hd hz un tr a2 bill
  have hi' := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg t)
    (one_le_pow₀ (Real.one_le_sqrt.mpr kp))) (by positivity)).trans hi
  apply (active_integral bp ru ine suc Q qe jp bn a1 norm base ss hd hz un tl hi').trans
  rw [Real.exp_le_exp]
  have du := kp.trans kx
  have u := loss_pos 1 bp ru
  linarith only [tc,mul_le_mul_of_nonneg_right uc
    (show 0 ≤ (I.card:ℝ)*Dsize n p by positivity),
    mul_le_mul_of_nonneg_right en (show 0 ≤ lossRate b ρ 1/8 by positivity)]

end Osc.Retain
end HD44.Six
