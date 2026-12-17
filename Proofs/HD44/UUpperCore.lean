import HD44.UShell
import HD44.UWaveTensor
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

variable {N : ℝ}

def TiltEst (M κ K b ρ L N τ : ℝ) :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
  ∀ P : RowLaw p, Laws P M κ K b ρ → ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
  ∀ θ : Vec p, On θ I → ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
    (∫ x, exp (2*score n θ x) ∂(P:Measure (Vec p)))^n ≤ exp (N*I.card*Dsize n p) ∧
    exp (-(N*I.card*Dsize n p)) ≤ Z (P:Measure (Vec p)) (score n θ)^n ∧
    Z (P:Measure (Vec p)) (score n θ)^n ≤ exp (N*I.card*Dsize n p)

/-- The center, chart and allowed real tilts are fixed independently of
the imaginary frequency and its direction. -/
def UpperBand (P : RowLaw p) (n : ℕ) [NeZero n] (Y : Correction.Faces n p)
    (center : Vec p) (D : Set (Rows n p)) (c H L G : ℝ) :=
  MeasurableSet D ∧ ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    (sample P n).real Dᶜ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) ∧
    ∀ s d z : Vec p, (∀ j, |s j| = 1) → On d I → On z I → (∑ j,z j^2 = 1) →
      (∑ j,d j^2 ≤ L*((I.card:ℝ)*Dsize n p)) →
      ∀ t : ℝ, c*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ |t| →
        |t| * (√(I.card:ℝ))^7*(√(Dsize n p))^9 ≤ H*(n:ℝ)^2 →
          ‖∫ X in D,popWave Y center s d z t X ∂sample P n‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p))

theorem uniform_upper_core {τ : ℝ} (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (an : 1 ≤ A) (cp : 0 < c) (hn : 0 ≤ H) (ln : 0 ≤ L) (gn : 0 ≤ G)
    (nn : 0 ≤ N) (tp : 0 < τ) (tilt : TiltEst M κ K b ρ L N τ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < δ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
    ∀ F : Fin p → Cubic p, (∀ j,(F j).Normalized n P A) →
    ∀ Y : Correction.Faces n p, (∀ j,Y j = (F j).face) →
      UpperBand P n Y (fun j => (F j).const) (region n F R) c H L G := by
  let U := G+N+6
  have up : 0 ≤ U := by unfold U;positivity
  let B := Cubic.normCost A M
  have ap := zero_le_one.trans an
  have bn : 1 ≤ B := an.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨C,cn,cl,ce⟩ := shell_price bp ru U
  obtain ⟨R,rn,δ₁,p₁,rare⟩ := fullBase_rare (by positivity : 0 ≤ 3*N+2*U) bn
  obtain ⟨S,sn,hS⟩ := length_cutoffs bn ln an up
  obtain ⟨δ₂,p₂,num⟩ := hS mn cp cn
  obtain ⟨J,jp,δ₃,p₃,shells⟩ := shell mn hn bp ru cp ln (add_nonneg rn sn) cn ce A κ K
  let δ₄ := (exp ((L+1)*(3*major A (R+S) J)) ^ 2)⁻¹
  have p₄ : 0 < δ₄ := by unfold δ₄; positivity
  refine ⟨R,rn,min τ (min δ₁ (min δ₂ (min δ₃ δ₄))),
    lt_min tp (lt_min p₁ (lt_min p₂ (lt_min p₃ p₄))),?_⟩
  intro n p hn' hp rate P law F norm Y hf
  simp only [lt_min_iff] at rate
  obtain ⟨rt,r₁,r₂,r₃,r₄⟩ := rate
  refine ⟨fullBase_meas ..,?_⟩
  intro I ine io
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have sc (j) := (F j).scale_of_normalized mn law.mom (norm j) j
  have fail := rare n p r₁ I.card kp io P F sc
  refine ⟨fail.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by unfold U;linarith) (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans size_lb)))),?_⟩
  intro s d z ss hd hz un tr t lo hi
  let θ : Vec p := fun j => s j*d j
  have ht : On θ I := fun j hj => by simp [θ,hd j hj]
  have te : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) := by
    refine le_trans (le_of_eq (sum_congr rfl (fun j _ => ?_))) tr
    rw [show θ j = s j*d j from rfl,mul_pow,←sq_abs (s j),ss j,one_pow,one_mul]
  obtain ⟨top,low,upper⟩ := tilt n p rt P law I ine io θ ht te
  obtain ⟨mp,au,u₀,u₁,u₂,bill,kx,es,eu,bs⟩ := num n p r₂ I.card kp io t lo
  exact original_transfer law.std law.mom norm sc hf rn sn jp ln ine ht te hd tr ss
    (fun _ => rfl) hz un top low upper fail (shells n p r₃ P law F norm I ine io θ ht te)
    cl le_rfl r₄ lo hi mp au u₀ u₁ u₂ bill kx es eu (bs I θ rfl ht te)

end Osc.Retain
end HD44.Six
