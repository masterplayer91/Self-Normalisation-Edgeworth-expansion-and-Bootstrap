import HD44.XGrade
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open Uniform.Cubic.Weighted
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u h H : ℝ}


def monoJet (n : ℕ) (μ : Measure Ω) (X Y Z W : Ω → ℂ) :=
  let A := a2 μ X Y
  let B := a3 μ X Y Z
  let C := a4 μ X Y Z W
  let D := a5 μ X Y Z W
  Complex.exp (n*A) * keep (n*B) (n*h2 A C) (n*h3 A B D)

theorem RawGraded.power (g : RawGraded μ X Y Z W t r e)
    (up : 0 < u) (ul : u ≤ 1)
    (small : 128*((n:ℝ)*r^3) ≤ u) (six : 128*((n:ℝ)*r^6) ≤ u^4)
    (err : n * (unitCost e * r^6 + exp 1 * ‖∫ x,X x ∂μ‖) ≤ u^4) :
    ‖(Uniform.Cubic.Weighted.transform μ X Y Z W)^n - monoJet n μ X Y Z W‖ ≤
      exp ((n:ℂ)*a2 μ X Y).re * ((exp 4+keepCost)*(u^4+u^4)) := by
  have s₁ : 128 * ∑ _ : Fin n, r^3 ≤ u := by simpa using small
  have s₂ : 128 * ∑ _ : Fin n, r^6 ≤ u^4 := by simpa using six
  obtain ⟨t₁,t₂,t₃⟩ := mixed_size (u:=fun _ : Fin n => r) (fun _ => g.rp.le) up s₁ s₂
  obtain ⟨b,c,d,l⟩ := g.local_bounds
  have ls (a b : ℝ) (ab : a ≤ b) :
      (∑ _ : Fin n,a) ≤ ∑ _ : Fin n,b := sum_le_sum fun _ _ => ab
  have a := third_grade (fun _ : Fin n => Uniform.Cubic.Weighted.transform μ X Y Z W)
    (fun _ => a2 μ X Y) (fun _ => a3 μ X Y Z) (fun _ => a4 μ X Y Z W)
    (fun _ => a5 μ X Y Z W) (e:=u^4) up.le ul
    ((ls _ _ b).trans (by rw [←mul_sum]; exact t₁))
    ((ls _ _ c).trans (by rw [←mul_sum]; exact t₂))
    ((ls _ _ d).trans (by rw [←mul_sum]; exact t₃))
    ((ls _ _ l).trans (by simpa [mul_add] using err))
  have eu := pow_le_one₀ up.le ul (n:=4)
  have bd := a.trans (mul_le_mul_of_nonneg_left (grade_cost up.le ul (by positivity) eu)
    (exp_pos _).le)
  simpa [monoJet,approx,k2,k3] using bd

end HD44.Six.Counts.SparseRank.Pop
