import HD44.VRegion
import HD44.VIdentity
import HD44.VFar
import HD44.VBandInversion
import HD44.UTilt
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

open Uniform.Cubic
open Counts.SparseRank (popLinear kernelBlock blockExponent blurWidth)
open Correction (Faces)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}

theorem tilt_estimate (ln : 0 ≤ L) :
    TiltEst M κ K b ρ L (tiltPrice M K L) (tiltLimit L) := by
  intro n p hn hp rate P law I ine hi θ ht tp
  obtain ⟨a,b⟩ := tilt_bounds law ht ine hi tp ln rate
  exact ⟨a,b,tilt_upper law ht ine hi tp ln rate⟩

theorem chart_payment (ine : I.Nonempty) (pr : Counts.massCost T κ + 5 + 4 ≤ G) :
    exp (-G*((I.card:ℝ)*Dsize n p)) ≤ exp (-blockExponent n p I.card T κ)/4 := by
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have kd := one_le_mul_of_one_le_of_one_le ku (size_lb (n:=n) (p:=p))
  rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_sub,exp_le_exp]
  unfold blockExponent
  linarith only [kd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_right pr (zero_le_one.trans kd)]

/-- A density comparison on every central signed orthant. -/
def Reduced (P : RowLaw p) (n : ℕ) [NeZero n] (Y : Faces n p)
    (a : Vec p) (D : Set (Rows n p)) (q T κ J c L G : ℝ) :=
  MeasurableSet D ∧ (∀ j,Measurable (Y j)) ∧
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let σ := scaleB n p I.card J q
    let h := heightB n p I.card J
    let e := blockExponent n p I.card T κ
    0 < σ ∧ σ ≤ 1 ∧ 0 < h ∧ σ*h = blurWidth n p I.card q ∧
      e + log (8*I.card) ≤ h^2/2 ∧ (sample P n).real Dᶜ ≤ exp (-e)/4 ∧
    (sample P n).real Dᶜ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) ∧
    ∀ s θ x : Vec p, (∀ j, |s j|=1) → On θ I →
      ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → 0 ≤ ∑ j,θ j*x j →
      ‖(density P Y a D s x I σ : ℂ) - lowPart P Y a D s θ x I σ c‖ ≤
        exp (-G*((I.card:ℝ)*Dsize n p))

theorem uniform_reduced (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (an : 1 ≤ A) (cp : 0 < c) (tn : 1 ≤ T) (ln : 0 ≤ L) (gn : 0 ≤ G) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ R : ℝ, 0 ≤ R ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < δ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
    ∀ F : Fin p → Cubic p, (∀ j,(F j).Normalized n P A) →
    ∀ Y : Faces n p, (∀ j,Y j = (F j).face) →
    ∀ q, Location n p q T →
      Reduced P n Y (fun j => (F j).const) (region n F R) q T κ J c L G := by
  let N := tiltPrice M K L
  obtain ⟨J,jp,pay,τ,pτ,scale⟩ := far_scale T κ L (N+1) G
  have hn := zero_le_one.trans (one_le_mul_of_one_le_of_one_le jp tn)
  let G' := max (L+(G+1)+(2*(J*T)+2)) (Counts.massCost T κ + 5 + 4)
  have gn' : 0 ≤ G' := le_trans (by positivity) (le_max_left ..)
  obtain ⟨R,rn,δ,pδ,red⟩ := uniform_upper_core mn bp ru an cp hn ln gn'
    (tiltPrice_nn M K L) (tiltLimit_pos L) (tilt_estimate (κ:=κ) ln)
  refine ⟨J,jp,R,rn,min (min τ δ) (min (tiltLimit L) (exp ((L+1)*A*R^3)^2)⁻¹),
    lt_min (lt_min pτ pδ) (lt_min (tiltLimit_pos L) (by positivity)),?_⟩
  intro n p hn' hp rate P law F norm Y hf q loc
  simp only [lt_min_iff] at rate
  obtain ⟨⟨r₁,r₂⟩,r₃,r₄⟩ := rate
  have up := red n p r₂ P law F norm Y hf
  have ym := region_meas_faces hf
  have ha : ∀ j, (F j).const = (fun j => (F j).const) j := fun _ => rfl
  refine ⟨up.1,ym,?_⟩
  intro I ine io
  obtain ⟨cut,sp,su,hp',w,tail⟩ := scale n p r₁ I ine io q loc
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  refine ⟨sp,su,hp',w,tail,(up.2 I ine io).1.trans (chart_payment ine (le_max_right ..)),?_,?_⟩
  · have g : G ≤ G' := le_trans (by linarith only [ln,hn] : G ≤ L+(G+1)+(2*(J*T)+2)) (le_max_left ..)
    exact (up.2 I ine io).1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg g)
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans size_lb))))
  intro s θ x ss ht tp tx
  have ds : On (fun j => s j*θ j) I := fun j hj => by simp [ht j hj]
  have ts : ∑ j,(s j*θ j)^2 ≤ L*((I.card:ℝ)*Dsize n p) := by
    refine le_trans (le_of_eq (sum_congr rfl (fun j _ => ?_))) tp
    rw [mul_pow,←sq_abs (s j),ss j,one_pow,one_mul]
  have ub := tilt_upper law ds ine io ts ln r₃
  have env := region_transform norm hf ha rn ln ht tp ub (size_of_rate r₄)
  obtain ⟨fi,fb⟩ := far_integral loc ku jp sp su tx tp pay cut c
    (transform_meas ym up.1 P _ s θ I) env
  obtain ⟨hi,hb⟩ := pop_band_inversion up cp hn (G:=G+1) (le_max_left ..)
    ym ine io ss ht tp sp su tx
  exact density_reduction ym up.1 (region_point norm hf ha rn s) ht sp
    (combine_regions ku hi hb fi fb).2

end Osc.Retain
end HD44.Six
