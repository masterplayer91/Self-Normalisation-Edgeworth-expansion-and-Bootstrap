import SelfNormalized.Section833Vectors
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {p k l : ℕ} [NeZero k] [NeZero l] [NeZero (k+l)]
namespace Weights
variable (w : Weights ι p) {P : Measure (Vec p)} [IsProbabilityMeasure P]

/-- Exact two-block reduction of the re-centred polynomial at a fixed level.
Only the error widths split. The fitted statistic uses the entire sample. -/
theorem matched_blocks (s : Moments P M) (mn : 0 ≤ M) (τ : ℝ) (dn : 0 ≤ D) :
    let d := √(D/((k+l:ℕ):ℝ))
    let F := w.forms
    let H := scoreFn P τ d F.quad F.cube F.envelope w.lin
    let m₀ := ∫ v, population F.quad F.cube w.lin H d v ∂P
    HasScore P H ((factor τ)^2*(4*(6*M+M))) ∧
    Integrable (population F.quad F.cube w.lin H d) P ∧
    ∃ E : Set (Fin (k+l) → Vec p), (Measure.pi (fun _ : Fin (k+l) => P)).real E ≤ (6*M+M)*(D^2/((k+l:ℕ):ℝ)) ∧
      ∀ (x : Fin k → Vec p) (y : Fin l → Vec p), Fin.append x y ∉ E →
      let z := Fin.append x y
      |D*empirical (F.fitted w.lin τ d (vectorMean z)) z - D*(empirical H z+m₀)| ≤
        charge (6*M) M τ*(D^2/((k+l:ℕ):ℝ)) +
        D*(F.meanWidth w.lin τ d vectorMean x + F.meanWidth w.lin τ d vectorMean y) := by
  intro d F H m₀
  obtain ⟨pr,li,lz⟩ := w.projection s mn
  obtain ⟨sc,j,E,e,h⟩ := F.fixed_level (n:=k+l) (w.marginal s) mn pr li lz τ dn
  refine ⟨sc,j,E,e,?_⟩
  intro x y hx z
  exact (h z hx (vectorMean z)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((F.reduce_width (w.mean_map (k+l)) τ d z).trans
      (width_split (w.mean_map (k+l)) (w.mean_map k) (w.mean_map l) τ d x y)) dn))

open Base

/-- Cost under the one-row likelihood tilt, for either block. -/
theorem block_price [NeZero n] {Q : ProbabilityMeasure (Vec p)} (s : Moments (Q:Measure (Vec p)) M)
    (mn : 0 ≤ M) {v : Vec p → ℝ} {a A : ℝ}
    (vm : Measurable v) (v₂ : Integrable (fun x => v x^2) (Q : Measure (Vec p)))
    (vb : (∫ x, v x^2 ∂(Q : Measure (Vec p))) ≤ 1)
    (cap : ∀ x, |a*v x| ≤ A) (τ d : ℝ) :
    let T := rowTilt Q (fun x => a*v x) (measurable_const.mul vm) cap
    let W := w.forms.meanWidth w.lin τ d (vectorMean (n:=n))
    Integrable W (sample T n) ∧ (∫ x, W x ∂sample T n) ≤ widthPrice n M A a τ d := by
  obtain ⟨pr,li,lz⟩ := w.projection s mn
  exact tilted_width (w.mean_map n) (w.marginal s) (w.centered s) mn pr li lz vm v₂ vb cap τ d

#print axioms matched_blocks
#print axioms block_price
end Weights

end OrdinaryWildThreeHalves.Calibration
