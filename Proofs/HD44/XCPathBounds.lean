import HD44.XCPath
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


structure PathBounds (P : RowLaw p) (n : ℕ) [NeZero n] (q a η T A : ℝ) : Prop where
  pad (x : Slot p → ℝ) (sh : Shift P n x) : padded η (a-correctionAt P n q a (-x))
  central (x : Slot p → ℝ) (sh : Shift P n x) :
    ∃ D : Rows p p, Osc.Cubic.Observed.scatter P n (-x) = gram D ∧ Tilt.Central n D q η T a ∧
      Tilt.Central n D q η T (a-correctionAt P n q a (-x))
  bounds (x : Slot p → ℝ) (sh : Shift P n x) (t : ℝ) (ht : t ∈ unitSeg)
    (j : Fin p) : MassSmooth n (movingFace P n q a j) (path x t) A

theorem path_bounds (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (tp : 0 < T) (b ρ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        located p q η (stepSize η) K → ∀ F : Mat p, Factor P F →
        PathBounds P n q a η T A := by
  obtain ⟨A,ap,hu⟩ := four_uniform ep mn kp ku tp b ρ
  let D := Tilt.Jet.Score.price η T κ
  refine ⟨A,ap,_,relativeWindow_pos mn ep kp K T D (stepSize η),?_⟩
  intro n p hn hp rate P law a ac q loc pos F fac
  obtain ⟨rs,tiny,room⟩ := window_bills mn ep (step_pos ep) rate
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have rel := chart_derivatives mn ep kp ku law loc pos tiny rs pa le_rfl
  have cost := cost_of_relative mn ep kp ku law loc pos tiny rs ac
    (Tilt.Jet.Score.price_one kp η T) rel
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have all (x : Slot p → ℝ) (sh : Shift P n x) (t : ℝ) (ht : t ∈ unitSeg) :
      padded η (a-correctionAt P n q a (path x t)) ∧
      (∃ D : Rows p p, Osc.Cubic.Observed.scatter P n (path x t) = gram D ∧ Tilt.Central n D q η T a ∧
      Tilt.Central n D q η T (a-correctionAt P n q a (path x t))) ∧
      ∀ j, MassSmooth n (movingFace P n q a j) (path x t) A := by
    obtain ⟨G,eq⟩ := shift_factor fac sh ht
    have cl := shift_close mn law.mom reg.small sh ht
    rw [eq] at cl
    have h := central_chart mn ep kp ku law loc pos tiny rs cl pa
    have e (s : Slot p) : |addCenter P n (path x t) s| ≤ widthGram n p M 4 :=
      (shift_slot sh ht s).trans (shift_width mn law.mom reg.small s)
    have nn := (abs_nonneg _).trans (e (.cov 0 0))
    have z : |correctionAt P n q a (path x t)| ≤ η/2 := by
      refine (correction_of_coordinates ?_ ?_ eq h).trans
        ((mul_le_mul_of_nonneg_right (cost G cl) nn).trans room)
      · intro t
        exact (e _).trans (by linarith only [nn])
      · intro t
        rw [coord33,abs_mul]
        exact (mul_le_mul (e _) (e _) (abs_nonneg _) nn).trans
          (by nlinarith only [mul_le_mul_of_nonneg_left reg.cap nn,nn])
    have pad : padded η (a-correctionAt P n q a (path x t)) := by
      apply central_shift ac
      rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
    have ctrl := central_chart mn ep kp ku law loc pos tiny rs cl pad
    have u (s : Slot p) := (e s).trans (reg.cap.trans (by norm_num : (1:ℝ)/2 ≤ 4))
    exact ⟨pad,⟨G,eq,h,ctrl⟩,hu law fac loc reg cl h eq ⟨fun _ => u _,fun _ _ _ => u _⟩
      (z.trans (by linarith [ac.1,ac.2])) ctrl⟩
  refine ⟨?_,?_,fun x sh t ht => (all x sh t ht).2.2⟩
  · intro x sh
    simpa only [path_zero] using (all x sh 0 ⟨le_rfl,zero_le_one⟩).1
  · intro x sh
    simpa only [path_zero] using (all x sh 0 ⟨le_rfl,zero_le_one⟩).2.1

end HD44.Six.Counts.SparseRank.Pop
