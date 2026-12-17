import HD44.CoreLoss
import HD44.Interactions
import HD44.TiltLoss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

open Wild45 (phi phase Weight W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
  {α u : Fin n → ℝ} {a : Fin n → Fin 6 → ℝ}
  {F : ι → Vec n → ℂ} {U : ι → ℝ} {S : Finset (Fin n)}

def Gap (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (c : ℝ) : Prop :=
  0 < c ∧ c ≤ 1 ∧ ∀ β : ℝ, ∀ z : Fin 6 → ℝ,
    ‖phi (tiltedW ν hw β : Measure ℝ) (phase z)‖ ≤
        exp (-max 0 (c*min 1 ((z 0)^2)-β^2))

theorem both_gaps :
    (∃ c, Gap W₁ Wild45.weight1 c) ∧ (∃ c, Gap W₂ Wild45.weight2 c) :=
  ⟨tilted_poly W₁ Wild45.weight1 ac1, tilted_poly W₂ Wild45.weight2 ac2⟩

def activeWave (S : Finset (Fin n)) (a : Fin n → Fin 6 → ℝ) (i : Fin n) (z : ℝ) : ℂ :=
  if i ∈ S then Complex.exp ((phase (a i) z : ℂ)*Complex.I) else 1

def lossAt (S : Finset (Fin n)) (α u : Fin n → ℝ) (c : ℝ) (i : Fin n) : ℝ :=
  if i ∈ S then max 0 (c*min 1 ((u i)^2) - (α i)^2) else 0

theorem paid (S : Finset (Fin n)) (α u : Fin n → ℝ) (c : ℝ) :
    c * (∑ i ∈ S, min 1 ((u i)^2)) - ∑ i,(α i)^2 ≤ ∑ i,lossAt S α u c i := by
  rw [mul_sum, ← Finset.sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ S)
    (f:=fun i => lossAt S α u c i) (by intro i _ hi; by_contra h; simp [lossAt,h] at hi)]
  simp only [Finset.filter_mem_eq_inter,univ_inter]
  refine le_trans (sub_le_sub_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg (α i))) _) ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i h
  simp [lossAt,h]

/-- Integral over the tilted multiplier rows. The interaction family may include
a constant and one-row real terms. No independence of the interactions is assumed. -/
theorem active_integral {hw : Weight ν} (gap : Gap ν hw c)
    (lead : ∀ i ∈ S, a i 0 = u i)
    (Fm : ∀ j, Measurable (F j)) (Fb : ∀ j x, ‖F j x‖ ≤ U j)
    (Un : ∀ j, 0 ≤ U j) (Ss : ι → Finset (Fin n)) (Fs : ∀ j, Uses (Ss j) (F j))
    (Sd : ∀ j,(Ss j).card ≤ 3) (α : Fin n → ℝ) :
    ‖∫ x, integrand (activeWave S a) F univ (fun _ => 1) x
       ∂indRows (fun i => tiltedW ν hw (α i))‖ ≤
      exp (-(c * ∑ i ∈ S, min 1 ((u i)^2)) + ∑ i,(α i)^2 + intCost * ∑ j,U j) := by
  let Q := fun i => tiltedW ν hw (α i)
  have fm : ∀ i, Measurable (activeWave S a i) := by
    intro i
    unfold activeWave
    by_cases h : i ∈ S
    · simp only [h,if_true,phase]
      fun_prop
    · simp [h]
  have fu : ∀ i y, ‖activeWave S a i y‖ ≤ 1 := by
    intro i y
    unfold activeWave
    split
    · exact (Complex.norm_exp_ofReal_mul_I _).le
    · simp
  have du : ∀ i, lossAt S α u c i ≤ 1 := by
    intro i
    have cp := gap.1
    have h := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) ((u i)^2)) cp.le
    unfold lossAt
    split
    · exact max_le zero_le_one (by nlinarith [gap.2.1,sq_nonneg (α i)])
    · exact zero_le_one
  have dec : ∀ i, ‖∫ y,activeWave S a i y ∂(Q i : Measure ℝ)‖ ≤ exp (-lossAt S α u c i) := by
    intro i
    by_cases h : i ∈ S
    · have z := gap.2.2 (α i) (a i)
      rw [lead i h] at z
      simpa only [activeWave,lossAt,h,if_true,Q,phi] using z
    · simp [activeWave,h,lossAt]
  have r := interactions Q fm fu du dec Fm Fb Un Ss Fs Sd (zero_le_one : (0:ℝ) ≤ 1)
     (measurable_const (a:=(1:ℂ))) (fun _ => norm_one.le)
     (show Uses (∅ : Finset (Fin n)) (fun _ : Vec n => (1:ℂ)) from fun _ _ _ _ => rfl) univ
  rw [card_empty,Nat.cast_zero,one_mul] at r
  exact r.trans (exp_le_exp.mpr (by linarith [paid S α u c]))
end Uniform
end HD44.Six
