import HD44.PopRetRedraw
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


/-- The upper-band population estimate for empirical polynomial faces, on
each bounded frozen base. The retained-law redraw identity is unconditional.
The h-row exceptional count probability and the m-row conditional transform
are both bounded by exp(-G·kD) for arbitrary fixed G. -/
theorem empirical_shell (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1) (cp : 0 < c)
    (ln : 0 ≤ L) (bn : 0 ≤ B) (ap : 1+4*M ≤ A) (G : ℝ) (κ K : ℝ) :
    ∃ C J τ : ℝ, 2 ≤ C ∧ 0 < J ∧ 0 < τ ∧
      ∀ n p : ℕ, ∀ [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ Y : Correction.Faces n p, Cubic.Empirical P A Y →
      ∃ F : Fin p → Cubic p, (∀ j, (F j).Normalized n P (3*A) ∧ Y j = (F j).face) ∧
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ θ : Vec p, On θ I → (∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) →
      let E := retained n F I J
      ∃ Q W : RowLaw p, (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ) ∧
        (W:Measure (Vec p)) = ProbabilityTheory.cond (Q:Measure (Vec p)) E ∧
        (Q:Measure (Vec p)).real Eᶜ ≤ 1/8 ∧
      ∀ t : ℝ, c*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ |t| →
        |t| * (√(I.card:ℝ))^198*(√(Dsize n p))^9 ≤ H*(n:ℝ)^2 →
        let h := length n p I.card C t
        h + 2 ≤ n ∧ C/2*I.card*Dsize n p ≤ h ∧
        (sample Q h).real {X | 2*(kept E X).card < h} ≤ exp (-G*((I.card:ℝ)*Dsize n p)) ∧
        (∀ T : Rows h p → ℂ, Integrable T (sample Q h) →
          ∫ X,T X ∂sample Q h = ∫ X,∫ Z,T (refill E X Z) ∂sample W h ∂sample Q h) ∧
        ∀ m : ℕ, h ≤ 2*m → m ≤ h →
        ∀ V : ∀ j, Fin (F j).count → ℝ, (∀ j i,|V j i| ≤ B) →
        ∀ s r₀ z : Vec p, (∀ j, |s j| = 1) → On r₀ I → On z I → (∑ j,z j^2 = 1) →
          (∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) →
          ‖∫ X,blockWave n F V s r₀ z t X ∂sample W m‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  let C := max 2 (max (16*G) (4*(G+1)/(lossRate b ρ 1/8)))
  have cn : 2 ≤ C := le_max_left ..
  have c1 : 16*G ≤ C := (le_max_left ..).trans (le_max_right ..)
  have lp := loss_pos 1 bp ru
  have c2 : G+1 ≤ C/4*(lossRate b ρ 1/8) := by
    have h : 4*(G+1) ≤ C*(lossRate b ρ 1/8) :=
      (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans (le_max_right ..))
    linarith only [h]
  obtain ⟨J,jp,τ,tp,hs⟩ := shell mn hn bp ru cp ln bn cn c2 (3*A) κ K
  refine ⟨C,J,min 1 τ,cn,jp,lt_min zero_lt_one tp,?_⟩
  intro n p hn' hp rate P law Y emp
  obtain ⟨r1,r2⟩ := lt_min_iff.mp rate
  choose F hf using Cubic.polynomial_of_empirical mn law.mom r1.le ap emp
  refine ⟨F,hf,?_⟩
  intro I ine io θ ht tilt
  obtain ⟨prob,bad,nz,W,eq,shell'⟩ := hs n p r2 P law F (fun j => (hf j).1) I ine io θ ht tilt
  let Q : RowLaw p := ⟨(P:Measure (Vec p)).tilted (score n θ),prob⟩
  let E := retained n F I J
  have me : MeasurableSet E := retained_meas ..
  refine ⟨Q,W,rfl,eq,bad,?_⟩
  intro t lo hi
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have u : (√(I.card:ℝ))^7 ≤ (√(I.card:ℝ))^198 := pow_le_pow_right₀
    (Real.one_le_sqrt.mpr kp) (by decide)
  have hi' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (abs_nonneg t))
    (by positivity)).trans hi
  obtain ⟨fit,long,decay⟩ := shell' t lo hi'
  refine ⟨fit,long,?_,fun _ h => refill_integral (P:=Q) me nz W eq h,decay⟩
  apply (count_bad (P:=Q) me bad _).trans
  rw [Real.exp_le_exp]
  have dx := size_lb (n:=n) (p:=p)
  linarith only [long,mul_le_mul_of_nonneg_right c1
    (show 0 ≤ (I.card:ℝ)*Dsize n p by positivity)]

end Osc.Retain
end HD44.Six
