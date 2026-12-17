import HD44.SwapExpansion
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

variable {f : Rows n p → ℝ} {U : ℝ} {Q : Fin n → RowLaw p}
theorem fixed_block (mg : ∀ l,MeasurableSet (G l)) (e : Split G x f H U)
    (du : d ≤ 1)
    (h : ∀ l ∈ active G x,
     ‖∫ y,one e t l y ∂(Q l:Measure (Vec p))‖ ≤ exp (-d)) :
    ‖phi (indRows Q) (fun y => t*f (mix G x y))‖ ≤
      exp (intCost*(|t| * U) - d * (active G x).card) := by
  let lss := fun l => if l ∈ active G x then d else 0
  have up (l : Fin n) : lss l ≤ 1 := by unfold lss;split <;> linarith
  have dec (l : Fin n) :
      ‖∫ y, one e t l y ∂(Q l:Measure (Vec p))‖ ≤ exp (-(lss l)) := by
    by_cases hl : l ∈ active G x
    · simpa [lss,hl] using h l hl
    simp [lss,hl,one,wave]
  have gs : Uses ∅ (fun _ : Rows n p => wave (t*e.const)) := by intros l hl y z; rfl
  have fs (i : Fin e.count) : Uses (e.rows i) (many e t i) := by
    intro l hl x z; rw [many,many,e.uses i l hl x z]
  have v := interactions Q (one_m mg e t) (fun _ _ => (wave_norm _).le) up dec
    (many_m e t) (many_b e t) (fun i => mul_nonneg (abs_nonneg _) (e.pos i)) e.rows fs
    e.rank zero_le_one measurable_const (fun _ => (wave_norm _).le) gs univ
  have eq : (∑ i,lss i) = d * (active G x).card := by
    simp [lss,←sum_filter,mul_comm]
  rw [eq,←mul_sum,one_mul,card_empty,Nat.cast_zero] at v
  change ‖∫ y,wave (t*f (mix G x y)) ∂indRows Q‖ ≤ _
  simp_rw [identity e]
  apply v.trans
  apply exp_le_exp.mpr
  have ip : 0 ≤ intCost := by unfold intCost; positivity
  linarith only [mul_le_mul_of_nonneg_left e.price (mul_nonneg ip (abs_nonneg t))]

theorem swap_decay (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q))
    (ss : |s|=1) (i k : Fin n) (y : Vec p × Vec p) (j : Fin p)
    (mg : ∀ l,MeasurableSet (G l)) {S : Finset (Fin n)}
    (rare : ∀ l ∈ S, (tiltedRows P loc ss j i k y l:Measure (Vec p)).real (G l)ᶜ ≤
       min (1/2) (lossRate b ρ T/4))
    (out : ∀ l,l ∉ S → G l = ∅) (fm : Measurable f)
    {E : Set (Rows n p)} (me : MeasurableSet E)
    (split : ∀ x ∉ E, Nonempty (Split G x f H U)) :
    ‖phi (indRows (tiltedRows P loc ss j i k y)) (fun z => t*f z)‖ ≤
      (indRows (tiltedRows P loc ss j i k y)).real E +
        exp (intCost*(|t| * U) - speedAt n b ρ T t / 4 * S.card) := by
  have pr (l) (hl : l ∈ S) :
      1/2 ≤ (tiltedRows P loc ss j i k y l:Measure (Vec p)).real (G l) := by
    have u := (rare l hl).trans (min_le_left _ _)
    rw [measureReal_compl (mg l),measureReal_univ_eq_one] at u
    linarith
  obtain ⟨dn,du⟩ := speed_range n T t bp ru
  apply Accept.average mg dn du pr (measurable_const.mul fm) me
  intro x hx
  obtain ⟨e⟩ := split x hx
  apply fixed_block mg e du
  intro l hl
  have a := (active_mem _ _).mp hl
  have ls : l ∈ S := by
    by_contra bad
    rw [out l bad] at a
    exact a
  have z := after_selection mn hn bp ru law loc small (e.ac l hl) (e.line l hl) lo hi
    (drift_bd loc ss j i k y l).1 (drift_bd loc ss j i k y l).2 (mg l) a
    ((rare l ls).trans (min_le_right _ _))
  simp only [one,if_pos hl]
  exact z
end Osc
end HD44.Six
