import HD44.ActiveIntegral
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

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]

/-- A single block, chosen before freezing, controls every admissible phase and
interaction family. The constants are independent of the order of the interaction sum. -/
theorem select_and_integrate [NeZero p] {hw : Weight ν} (gap : Gap ν hw c)
    {u : Fin n → ℝ} {A : Fin p → Fin n → ℝ} {T : ι → Sel.block n} {w : ι → ℝ}
    (sp : 0 ≤ s) (su : s ≤ 1) (small : s*D^2 ≤ D) (lp : log (4*p) ≤ 2*D)
    (big : 4*log 4 ≤ s * ∑ i,min 1 ((u i)^2))
    (an : ∀ j i, 0 ≤ A j i) (au : ∀ j i, A j i ≤ 1/2)
    (cap : ∀ j, ∑ i,A j i ≤ D^2)
    (wn : ∀ j, 0 ≤ w j) (two : ∀ j, 2 ≤ (T j).card)
    (mass : ∑ j,w j ≤ M) (rp : 0 < M*s^2) :
    ∃ S : Sel.block n, (∀ j, ∑ i ∈ S,A j i ≤ 4*D) ∧
      ∀ (F : ι → Vec n → ℂ) (U : ι → ℝ) (Ss : ι → Sel.block n)
        (a : Fin n → Fin 6 → ℝ) (α : Fin n → ℝ) (b : ℝ),
      (∀ i ∈ S, a i 0 = u i) →
      (∀ j, Measurable (F j)) → (∀ j x, ‖F j x‖ ≤ U j) →
      (∀ j, 0 ≤ U j) → (∀ j, Uses (Ss j) (F j)) → (∀ j,(Ss j).card ≤ 3) →
      (∑ j,U j) ≤ b + Sel.cost T w S →
      ‖∫ x, integrand (activeWave S a) F univ (fun _ => 1) x
         ∂indRows (fun i => tiltedW ν hw (α i))‖ ≤
        exp (-(c * (s * ∑ i,min 1 ((u i)^2)) / 4) + ∑ i,(α i)^2 +
          intCost * (b + 4*(M*s^2))) := by
  obtain ⟨S,loss,cols,bill⟩ := Sel.select (d:=fun i => min 1 ((u i)^2))
    sp su (fun i => by positivity) (fun _ => min_le_left ..) big an au
    (columns sp small lp cap) wn rp (budget sp su wn two mass)
  refine ⟨S,cols,?_⟩
  intro F U Ss a α b lead Fm Fb Un Fs Sd bound
  refine (active_integral gap lead Fm Fb Un Ss Fs Sd α).trans (exp_le_exp.mpr ?_)
  have hi : 0 ≤ intCost := by unfold intCost; positivity
  have paidLoss := mul_le_mul_of_nonneg_left loss gap.1.le
  have paidCost := mul_le_mul_of_nonneg_left (bound.trans (add_le_add_left bill _)) hi
  linarith
end Uniform
end HD44.Six
