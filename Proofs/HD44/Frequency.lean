import HD44.TiltLoss
import HD44.Interactions
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

open Wild45 (phi phase Weight W₁ W₂)

def osc (a : Fin 6 → ℝ) (x : ℝ) := Complex.exp ((phase a x : ℂ)*Complex.I)
def powerLoss (a : Fin 6 → ℝ) := min 1 (a 0 ^ 2)
def contracts (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (c : ℝ) :=
    ∀ α : ℝ, ∀ a : Fin 6 → ℝ,
      ‖phi (tiltedW ν hw α : Measure ℝ) (phase a)‖ ≤
        exp (-max 0 (c*powerLoss a-α^2))

theorem both_runs :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ contracts W₁ Wild45.weight1 c ∧ contracts W₂ Wild45.weight2 c := by
  obtain ⟨c,cp,cu,h⟩ := tilted_poly W₁ Wild45.weight1 ac1
  obtain ⟨d,dp,du,j⟩ := tilted_poly W₂ Wild45.weight2 ac2
  refine ⟨min c d,lt_min cp dp,(min_le_left ..).trans cu,?_,?_⟩
  · intro α a
    exact (h α a).trans (exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl
      (sub_le_sub (mul_le_mul_of_nonneg_right (min_le_left ..) (by unfold powerLoss;positivity)) le_rfl))))
  · intro α a
    exact (j α a).trans (exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl
      (sub_le_sub (mul_le_mul_of_nonneg_right (min_le_right ..) (by unfold powerLoss;positivity)) le_rfl))))

abbrev laws (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (u : Fin n → ℝ) :=
  fun i => tiltedW ν hw (u i)
def transform {J : Type*} [Fintype J] (ν : ProbabilityMeasure ℝ) (hw : Weight ν)
    (α : Fin n → ℝ) (a : Fin n → Fin 6 → ℝ) (F : J → (Fin n → ℝ) → ℂ) :=
  ∫ x, (∏ i,osc (a i) (x i)) * Complex.exp (∑ j,F j x) ∂indRows (laws ν hw α)

theorem frequency {ν : ProbabilityMeasure ℝ} {hw : Weight ν} (hc : contracts ν hw c)
    (cp : 0 < c) (cu : c ≤ 1) {J : Type*} [Fintype J] {F : J → (Fin n → ℝ) → ℂ}
    {U : J → ℝ} (α : Fin n → ℝ) (a : Fin n → Fin 6 → ℝ)
    (Fm : ∀ j, Measurable (F j)) (Fb : ∀ j x, ‖F j x‖ ≤ U j)
    (Un : ∀ j, 0 ≤ U j) (Ss : J → Finset (Fin n)) (Fs : ∀ j, Uses (Ss j) (F j))
    (Sd : ∀ j,(Ss j).card ≤ 3) :
    ‖transform ν hw α a F‖ ≤
      exp ((∑ i,α i ^2) - c*(∑ i,powerLoss (a i)) + intCost*(∑ j,U j)) := by
  let f := fun i => osc (a i)
  let d := fun i => max 0 (c*powerLoss (a i)-(α i)^2)
  have fm : ∀ i, Measurable (f i) := by intro i;unfold f osc phase;fun_prop
  have fu : ∀ i y, ‖f i y‖ ≤ 1 := by
    intro i y; unfold f osc;rw [Complex.norm_exp];simp
  have du (i) : d i ≤ 1 := by
    apply max_le zero_le_one
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    exact (mul_le_mul cu (min_le_left ..) (by positivity) zero_le_one).trans_eq (one_mul _)
  have z := interactions (laws ν hw α) fm fu du (fun i => hc (α i) (a i))
    Fm Fb Un Ss Fs Sd zero_le_one (measurable_const (a:=(1:ℂ)))
    (fun _ => (norm_one (α:=ℂ)).le) (T:=∅) (fun _ _ _ _ => rfl) univ
  simp only [integrand,mul_one,card_empty,Nat.cast_zero,zero_sub,one_mul] at z
  refine z.trans (exp_le_exp.mpr (add_le_add ?_ le_rfl))
  rw [mul_sum,←sum_sub_distrib,←sum_neg_distrib]
  apply sum_le_sum
  intro i _
  rw [←neg_sub (c*powerLoss (a i)) (α i^2)]
  exact neg_le_neg (le_max_right ..)

end HD44.Six
