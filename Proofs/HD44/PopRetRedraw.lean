import HD44.PopRetCount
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


def redraw (A : Set (Vec p)) (x y : Vec p) := if x ∈ A then y else x
def refill (A : Set (Vec p)) (X Y : Rows m p) := fun i => redraw A (X i) (Y i)

theorem redraw_mp (me : MeasurableSet E) (nz : (P:Measure (Vec p)) E ≠ 0)
    (W : RowLaw p) (eq : (W:Measure (Vec p)) = ProbabilityTheory.cond (P:Measure (Vec p)) E) :
    MeasurePreserving (fun z => redraw E z.1 z.2)
      ((P:Measure (Vec p)).prod (W:Measure (Vec p))) (P:Measure (Vec p)) := by
  have m : Measurable (fun z : Vec p × Vec p => redraw E z.1 z.2) :=
    Measurable.ite (measurable_fst me) measurable_snd measurable_fst
  refine ⟨m,?_⟩
  ext A ma
  let S := E ×ˢ (Set.univ : Set (Vec p))
  let U := (fun z : Vec p × Vec p => redraw E z.1 z.2) ⁻¹' A
  have h : U ∩ S = E ×ˢ A := by
    ext z
    simp only [U,S,Set.mem_preimage,Set.mem_inter_iff,Set.mem_prod,Set.mem_univ,and_true]
    unfold redraw;split <;> tauto
  have l : U \ S = (A \ E) ×ˢ (Set.univ : Set (Vec p)) := by
    ext z
    simp only [U,S,Set.mem_preimage,Set.mem_diff,Set.mem_prod,Set.mem_univ,and_true]
    unfold redraw;split <;> tauto
  rw [Measure.map_apply m ma]
  change ((P:Measure (Vec p)).prod (W:Measure (Vec p))) U = _
  rw [←measure_inter_add_diff U (show MeasurableSet S from me.prod MeasurableSet.univ),h,l,
    Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,eq,ProbabilityTheory.cond_apply me,
    ←mul_assoc,ENNReal.mul_inv_cancel nz (measure_ne_top _ _),one_mul,Set.inter_comm E A,
    measure_inter_add_diff _ me]

theorem refill_mp (me : MeasurableSet E) (nz : (P:Measure (Vec p)) E ≠ 0)
    (W : RowLaw p) (eq : (W:Measure (Vec p)) = ProbabilityTheory.cond (P:Measure (Vec p)) E)
    (m : ℕ) :
    MeasurePreserving (fun z => refill E z.1 z.2) ((sample P m).prod (sample W m)) (sample P m) := by
  let R := fun _ : Fin m => (P:Measure (Vec p))
  let S := fun _ : Fin m => (W:Measure (Vec p))
  have h := (measurePreserving_arrowProdEquivProdArrow (Vec p) (Vec p) (Fin m) R S).symm
  have v := measurePreserving_pi (fun i => (R i).prod (S i)) R
    (f:=fun _ z => redraw E z.1 z.2) (fun _ => redraw_mp me nz W eq)
  exact v.comp h

theorem refill_integral (me : MeasurableSet E) (nz : (P:Measure (Vec p)) E ≠ 0)
    (W : RowLaw p) (eq : (W:Measure (Vec p)) = ProbabilityTheory.cond (P:Measure (Vec p)) E)
    {T : Rows m p → ℂ} (hi : Integrable T (sample P m)) :
    ∫ X,T X ∂sample P m = ∫ X,∫ Y,T (refill E X Y) ∂sample W m ∂sample P m := by
  have mp := refill_mp me nz W eq m
  have q := (mp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have r := integral_map (μ:=(sample P m).prod (sample W m))
    mp.measurable.aemeasurable (f:=T) (by rw [mp.map_eq]; exact hi.aestronglyMeasurable)
  rw [mp.map_eq] at r
  exact r.trans (integral_prod _ q)

end Osc.Retain
end HD44.Six
