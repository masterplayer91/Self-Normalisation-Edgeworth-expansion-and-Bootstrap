import HD44.PopRetPopulation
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


def project (S : Finset (Fin m)) (X : Rows m p) : Rows S.card p :=
  fun i => X (S.equivFin.symm i)

theorem project_mp (S : Finset (Fin m)) (P : RowLaw p) :
    MeasurePreserving (project S) (sample P m) (sample P S.card) := by
  letI : Fintype {i : Fin m // i ∈ S} := Finset.Subtype.fintype S
  letI : Fintype {i : Fin m // ¬ i ∈ S} := inferInstance
  have h := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin m => (P:Measure (Vec p))) (fun i => i ∈ S)
  have v := measurePreserving_piCongrLeft
    (fun _ : Fin S.card => (P:Measure (Vec p))) S.equivFin
  have fst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν] :
      MeasurePreserving Prod.fst (μ.prod ν) μ := ⟨measurable_fst,by simp⟩
  have z : IsProbabilityMeasure (Measure.pi (fun _ : {i : Fin m // ¬ i ∈ S} => (P:Measure (Vec p)))) := ⟨by simp [Measure.pi_univ]⟩
  have a := fst.comp h
  have a' : MeasurePreserving (fun X : Rows m p => fun i : S => X i)
    (sample P m) (Measure.pi (fun _ : S => (P:Measure (Vec p)))) := by
    convert a using 1
    congr 1; apply Subsingleton.elim
  have e := v.comp a'
  convert e using 1
  funext x i
  simp [Function.comp_apply,project,MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply,MeasurableEquiv.piEquivPiSubtypeProd]

theorem project_sum (S : Finset (Fin m)) (f : Vec p → ℝ) (X : Rows m p) :
    (∑ i,f (project S X i)) = ∑ i ∈ S,f (X i) := by
  rw [Finset.sum_subtype S (fun i => Iff.rfl)]
  exact Fintype.sum_equiv S.equivFin.symm (fun i => f (project S X i))
    (fun i => f (X i)) (fun _ => rfl)

theorem refill_sum (E : Set (Vec p)) (f : Vec p → ℝ) (X Y : Rows m p) :
    (∑ i,f (refill E X Y i)) =
      (∑ i ∈ (kept E X)ᶜ,f (X i)) + ∑ i,f (project (kept E X) Y i) := by
  rw [←sum_add_sum_compl (kept E X) (fun i => f (refill E X Y i)),add_comm,project_sum]
  congr 1
  · apply sum_congr rfl
    intro i h
    have a : X i ∉ E := by simpa [kept] using h
    simp [refill,redraw,a]
  · apply sum_congr rfl
    intro i h
    have a : X i ∈ E := by simpa [kept] using h
    simp [refill,redraw,a]

end Osc.Retain
end HD44.Six
