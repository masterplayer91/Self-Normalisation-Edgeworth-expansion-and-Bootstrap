import HD44.PopRetLength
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


/-- At every frequency of the §6 upper band, the same predetermined set of
retained rows works for every bounded frozen base and every direction. The
preliminary block leaves room for two omitted observations. -/
def Shell (P : RowLaw p) (n : ℕ) (F : Fin p → Cubic p) (I : Finset (Fin p)) (J : ℝ)
    (θ : Vec p) (B c H L G C : ℝ) : Prop :=
  let Q := (P:Measure (Vec p)).tilted (score n θ)
  let E := retained n F I J
  IsProbabilityMeasure Q ∧ Q.real Eᶜ ≤ 1/8 ∧ Q E ≠ 0 ∧
  ∃ W : RowLaw p, (W:Measure (Vec p)) = goodLaw P n F I J θ ∧
  ∀ t : ℝ, c*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ |t| →
    |t| * (√(I.card:ℝ))^7*(√(Dsize n p))^9 ≤ H*(n:ℝ)^2 →
    let h := length n p I.card C t
    h + 2 ≤ n ∧ C/2*I.card*Dsize n p ≤ h ∧
    ∀ m : ℕ, h ≤ 2*m → m ≤ h →
    ∀ V : ∀ j, Fin (F j).count → ℝ, (∀ j i,|V j i| ≤ B) →
    ∀ s r₀ z : Vec p, (∀ j, |s j| = 1) → On r₀ I → On z I → (∑ j,z j^2 = 1) →
      (∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) →
      ‖∫ X,blockWave n F V s r₀ z t X ∂sample W m‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p))

theorem shell (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1) (cp : 0 < c)
    (ln : 0 ≤ L) (bn : 0 ≤ B) (cn : 2 ≤ C) (uc : G+1 ≤ C/4*(lossRate b ρ 1/8))
    (A : ℝ) (κ K : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ n p : ℕ, ∀ [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ F : Fin p → Cubic p, (∀ j,(F j).Normalized n P A) →
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ θ : Vec p, On θ I → (∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) →
      Shell P n F I J θ B c H L G C := by
  let J := retainPrice (Cubic.normCost A M) b ρ
  let Z := max 2 (max ((C/c^2)^2) (toll C c H A B J L))
  obtain ⟨τ,tp,num⟩ := Uniform.Cubic.one_cutoff mn zero_lt_one (le_refl (0:ℝ)) cp C Z
  refine ⟨J,retainPrice_pos bp ru _,min τ (cutoffRate M A B H b ρ L J),
    lt_min tp (cutoffRate_pos mn hn bp ru _ _ _ _),?_⟩
  intro n p hn' hp rate P law F norm I ine io θ ht tilt
  obtain ⟨r1,r2⟩ := lt_min_iff.mp rate
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  obtain ⟨_,kx,cut,z,size,_⟩ := num n p r1 I.card kp io
  obtain ⟨du,zc,bill⟩ := (by simpa only [Z,max_le_iff] using z :
    2 ≤ Dsize n p ∧ (C/c^2)^2 ≤ Dsize n p ∧ toll C c H A B J L ≤ Dsize n p)
  have cut' : C ≤ c^2*√(Dsize n p) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Real.le_sqrt_of_sq_le zc)
  obtain ⟨prob,bad,nz,pr,_⟩ := phase_success law norm mn hn bp ru ln ine io ht tilt rfl r2
  let W : RowLaw p := ⟨goodLaw P n F I J θ,pr⟩
  refine ⟨prob,bad,nz,W,rfl,?_⟩
  intro t lo hi
  obtain ⟨tl,room⟩ := lower_size cp cn kp du cut size lo
  obtain ⟨fit,long,ret⟩ := choose_length cn kp room
  refine ⟨fit,long,?_⟩
  intro m low high V base s d z ss hd hz un tr
  obtain ⟨mp,en,rows⟩ := ret m low high
  haveI : NeZero m := ⟨mp.ne'⟩
  exact block_decay law norm mn hn bp ru ln ine io ht tilt rfl r2 W rfl bn base ss hd hz un tr
    cp (by linarith : 0 ≤ C) uc kx cut' size bill tl lo hi en rows

end Osc.Retain
end HD44.Six
