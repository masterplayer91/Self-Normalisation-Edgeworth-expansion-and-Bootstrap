import SelfNormalized.Section838StripFull
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 720000
open Set
variable [NeZero p]

def margin (p : ℕ) (s : ℝ) :=
  1/densityScale p + √(2*(1/densityScale p)/(1+|s|))

/-- In a thin strip only a coordinate crossing a deterministic *lower* level
can matter. This handles ties and uses no independence of the statistic and
the estimated shift. -/
theorem active {w₁ : Rows k p → ℝ} {w₂ : Rows m p → ℝ}
    (q₁ : Guard (k+m) A ρ u s Y w₁) (q₂ : Guard (k+m) A ρ u s Y w₂)
    (x : Rows (k+m) p) :
    let W := w₁ (halves k m x).1 + w₂ (halves k m x).2
    let v := shift (k+m) Y x
    |maximum .upper x + v - s| ≤ W → densityScale p*W < 1 →
    ∃ j : Fin p, s-margin p s ≤ component x j ∧
       |component x j + v - s| ≤ W ∧ W ≤ 1/densityScale p := by
  intro W v hx small
  have qp : 0 < densityScale p := by unfold densityScale; positivity
  have wcap : W ≤ 1/densityScale p := (le_div_iff₀' qp).mpr small.le
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p))
    (fun j => coordScore .upper (component x j))
  have eq : maximum .upper x = component x j := h
  rw [eq] at hx
  refine ⟨j,?_,hx,wcap⟩
  let z := shift (k+m) Y (halves k m x).1
  let t := shift (k+m) Y (halves k m x).2
  have vt : v = z + t := by
    simp only [v,z,t,shift,halves]
    rw [Fin.sum_univ_add]
    ring
  have ap : 0 < 1+|s| := by positivity
  have vs : v^2 ≤ 2*(1/densityScale p)/(1+|s|) := by
    apply (le_div_iff₀ ap).mpr
    have co : (1+|s|)*z^2+(1+|s|)*t^2 ≤ 1/densityScale p :=
      (add_le_add (q₁ (halves k m x).1).1 (q₂ (halves k m x).2).1).trans wcap
    rw [vt]
    linarith only [co,mul_nonneg ap.le (sq_nonneg (z-t))]
  have ve := le_sqrt_of_sq_le vs
  have h0 : s ≤ component x j + (W + v) := by linarith only [(abs_le.mp hx).1]
  exact sub_le_iff_le_add.mpr (h0.trans (add_le_add le_rfl (add_le_add wcap ve)))

#print axioms active
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
