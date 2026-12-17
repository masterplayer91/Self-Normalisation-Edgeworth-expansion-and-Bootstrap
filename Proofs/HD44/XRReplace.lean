import HD44.XRThird
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


open TrialPoly (Coord covar)
variable {α β : Type} [Fintype α] [Fintype β] {k : ℕ} {R e : ℝ}
variable {c : ℂ} {L g : Slot p → ℂ} {Q h : Slot p → Slot p → ℂ}
variable {g₀ : Coord p → ℂ} {h₀ : Coord p → Coord p → ℂ}

/-- Replace both face tensors in a contraction. Each retained term involving
a third-moment slot gains one power of the scale from the face coefficient.
The covariance terms gain two powers from the coefficient difference. -/
theorem replace_coeff (co : 1 ≤ C) (ko : 1 ≤ (k:ℝ)) (ep : 0 < e) (eu : e ≤ 1)
    (rn : 0 ≤ R) (gm : ∑ s, ‖g s‖ ≤ C*k) (hm : ∑ s, ∑ j, ‖h s j‖ ≤ C*k)
    (one : ∑ i, ‖g (covar i) - g₀ i‖ ≤ C*k*e^2)
    (two : ∑ i, ∑ j, ‖h (covar i) (covar j) - h₀ i j‖ ≤ C*k*e^2)
    (third1 : (∑ i, if SingleThird ![i] then ‖g i‖ else 0) ≤ C*k*e)
    (third2 : (∑ i, ∑ j, if SingleThird ![i,j] then ‖h i j‖ else 0) ≤ C*k*e)
    (hc : ‖c-1‖ ≤ R*e^2)
    (hl : ∀ s, ‖L s‖ ≤ if isCov s then R*e^2 else if isThird s then R*e^3 else 0)
    (hq : ∀ s j, ‖Q s j + Q j s‖ ≤ if isCov s ∧ isCov j then R*e^2 else
      if SingleThird ![s,j] then R*e^3 else 0) :
    let z := contraction c (L ∘ covar) (fun i j => Q (covar i) (covar j)) g₀ h₀
    ‖contraction c L Q g h - z‖ ≤ R * exp ((10*C)*k) * e^4 ∧
    ‖z - 1‖ ≤ R * exp ((10*C)*k) * e^2 := by
  have ho := one_le_mul_of_one_le_of_one_le co ko
  have hn := zero_le_one.trans ho
  have lm := Row.lift_l1 (f:=covar) (A:=isCov) Row.sum_cov gm
  have l₁ := Row.support (f:=covar) (A:=isCov) (D:=isThird) (w:=g) (L:=L) (y:=g₀)
    Row.sum_cov (fun _ => trivial) hn ep.le eu rn lm one
    (by simpa only [Row.single_one] using third1) hl
  let f (i : Coord p × Coord p) := (covar i.1,covar i.2)
  let A (s : Slot p × Slot p) := isCov s.1 ∧ isCov s.2
  let D (s : Slot p × Slot p) := SingleThird ![s.1,s.2]
  have pull {γ : Type} [AddCommMonoid γ] (z : Slot p × Slot p → γ) :
      (∑ s, @ite γ (A s) (Classical.propDecidable (A s)) (z s) 0) = ∑ i, z (f i) := by
    refine Eq.trans ?_ (Row.sum_cov2 z)
    apply sum_congr rfl
    intro s _
    by_cases hs : isCov s.1 ∧ isCov s.2 <;> simp [A,hs]
  have qm := Row.lift_l1 (f:=f) (A:=A) pull (Row.quad_mass ho gm hm)
  have qd := Row.quad_dist (g:=g ∘ covar) (h:=fun i j => h (covar i) (covar j))
    ho ep.le eu lm one two
  have qt := Row.quad_third ho ep.le gm third1 third2
  have l₂ := Row.support (f:=f) (A:=A) (D:=D) (w:=Row.quadWeight g h)
    (L:=Row.sym Q) (y:=Row.quadWeight g₀ h₀)
    pull (fun _ => ⟨trivial,trivial⟩) (by positivity) ep.le eu rn qm qd qt
    (fun s => by simpa only [Row.sym,A,D] using hq s.1 s.2)
  dsimp only
  rw [Row.contract_sym,Row.contract_sym,mul_assoc (10:ℝ) C]
  exact Row.replace_bounds ho rn ep.le hc l₁ l₂

end HD44.Six.Counts.SparseRank.Pop
