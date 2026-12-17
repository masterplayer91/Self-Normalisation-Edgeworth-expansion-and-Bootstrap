import HD44.RBlockBumpProduct
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y D : Rows n p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}

namespace Block

def iteratePrice (c U : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => mix c U (iteratePrice c U n)

lemma iterate_nn (c : ℝ) (u : 0 ≤ U) (n : ℕ) : 0 ≤ iteratePrice c U n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (add_nonneg u ih) (cross_nn _ _ _)

lemma Priced.inv (hf : Priced P z q U f) (one : f z = 1) (cp : 0 < c) (cq : c ≤ q) :
    Priced P z q (iteratePrice c U 4) (fun x => (f x)⁻¹) := by
  have qp := cp.trans_le cq
  have un := hf.nn
  let g := fun x => (f x)⁻¹
  have u : f z ≠ 0 := by rw [one]; norm_num
  have sm : ContDiffAt ℝ ∞ g z := hf.smooth.inv u
  have gz : g z = 1 := by simp [g,one]
  have fg : f*g =ᶠ[𝓝 z] (fun _ => (1:ℝ)) := by
    filter_upwards [hf.smooth.continuousAt.eventually_ne u] with y hy
    exact mul_inv_cancel₀ hy
  refine ⟨iterate_nn c un _, sm, by simp [one], ?_⟩
  suffices h : ∀ k : ℕ, k ≤ 4 → ∀ ws : List E, ws ≠ [] → (∀ a ∈ ws, P a) → ws.length ≤ k →
      |jet ws g z| ≤ iteratePrice c U k / q^2 from h 4 le_rfl
  intro k
  induction k with
  | zero =>
    intro _ _ ne _ len
    exact False.elim (by have := List.length_pos_of_ne_nil ne;omega)
  | succ k ih =>
    intro hk ws ne good len
    have kn := iterate_nn c un k
    have h4 := len.trans hk
    have b := (Level.prod_residual hf.smooth sm (by positivity : 0 ≤ U/q^2)
      (by positivity : 0 ≤ iteratePrice c U k / q^2) ne good
      (fun xs h l d => hf.coeff xs h d (l.le.trans h4))
      (fun xs h l d => ih (by omega) xs h d (by omega))).trans
      (cross_price cp cq un kn _ h4)
    rw [jet_near fg, Level.const ne, one, gz, one_mul,mul_one] at b
    rw [iteratePrice,mix,add_div,add_div]
    have a := hf.coeff ws ne good h4
    have t : 0 ≤ iteratePrice c U k / q^2 := by positivity
    exact abs_le.mpr ⟨by linarith only [t,(abs_le.mp a).2,(abs_le.mp b).2],
      by linarith only [t,(abs_le.mp a).1,(abs_le.mp b).1]⟩

lemma Priced.sqrt (hf : Priced P z q U f) (one : f z = 1) (cp : 0 < c) (cq : c ≤ q) :
    Priced P z q (iteratePrice c U 4) (fun x => √(f x)) := by
  have qp := cp.trans_le cq
  have un := hf.nn
  let g := fun x => √(f x)
  have u : 0 < f z := by rw [one]; norm_num
  have sm : ContDiffAt ℝ ∞ g z := hf.smooth.sqrt u.ne'
  have gz : g z = 1 := by simp [g,one]
  have gg : g*g =ᶠ[𝓝 z] f := by
    filter_upwards [hf.smooth.continuousAt.eventually (lt_mem_nhds u)] with y hy
    exact Real.mul_self_sqrt (le_of_lt hy)
  refine ⟨iterate_nn c un _, sm, by simp [one], ?_⟩
  suffices h : ∀ k : ℕ, k ≤ 4 → ∀ ws : List E, ws ≠ [] → (∀ a ∈ ws, P a) → ws.length ≤ k →
      |jet ws g z| ≤ iteratePrice c U k / q^2 from h 4 le_rfl
  intro k
  induction k with
  | zero =>
    intro _ _ ne _ len
    exact False.elim (by have := List.length_pos_of_ne_nil ne;omega)
  | succ k ih =>
    intro hk ws ne good len
    have kn := iterate_nn c un k
    have h4 := len.trans hk
    have d : ∀ xs : List E, xs ≠ [] → xs.length < ws.length → (∀ a ∈ xs,P a) →
        |jet xs g z| ≤ iteratePrice c U k / q^2 :=
      fun xs h l e => ih (by omega) xs h e (by omega)
    have b := (Level.prod_residual sm sm (by positivity : 0 ≤ iteratePrice c U k / q^2)
      (by positivity : 0 ≤ iteratePrice c U k / q^2) ne good d d).trans
      (Level.cap_mul cp cq kn _ (by omega))
    rw [jet_near gg,gz,one_mul,mul_one] at b
    rw [iteratePrice,mix,add_div,add_div]
    have a := hf.coeff ws ne good h4
    have t : 0 ≤ iteratePrice c U k / q^2 := by positivity
    have bound : 4^6*(iteratePrice c U k/c)^2/q^2 ≤ cross c U (iteratePrice c U k)/q^2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (by positivity)
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left un) cp.le
    have x := b.trans bound
    exact abs_le.mpr ⟨by linarith only [t,(abs_le.mp a).1,(abs_le.mp x).2,
      (abs_le.mp a).2,(abs_le.mp x).1],
      by linarith only [t,(abs_le.mp a).1,(abs_le.mp x).2,(abs_le.mp a).2,(abs_le.mp x).1]⟩

end Block

end HD44.Six.Counts.SparseRank.TrialPoly
