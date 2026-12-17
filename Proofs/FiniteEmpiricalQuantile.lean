import FiniteCalibration

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FiniteEmpiricalQuantile

variable {ι : Type*} [Fintype ι] [Nonempty ι]

abbrev mass (E:ι→Prop):ℝ := EmpiricalCalibration.freq E
abbrev left (f:ι→ℝ) (a:ℝ):ℝ := EmpiricalCalibration.tableQuantile f a

theorem mass_congr {E F:ι→Prop} (h:∀i,E i↔F i):mass E=mass F:=
  congrArg mass (funext (fun i=>propext (h i)))
private theorem adm (f : ι → ℝ) {a:ℝ} (lo:0<a)(hi:a≤1):
    {t:ℝ | a≤mass (fun i=>f i≤t)}.Nonempty ∧ BddBelow {t:ℝ | a≤mass (fun i=>f i≤t)} := by
  classical
  obtain ⟨j,_,top⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨k,_,bot⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  constructor
  · refine ⟨f j,?_⟩
    have topEq:mass (fun i=>f i≤f j)=1:=EmpiricalCalibration.freq_univ _ (fun i=>top _ (Finset.mem_univ _))
    exact hi.trans_eq topEq.symm
  · refine ⟨f k,fun t at' =>?_⟩
    by_contra! under
    have botEq:mass (fun i=>f i≤t)=0:=EmpiricalCalibration.freq_empty _ (fun i=>not_le_of_gt (under.trans_le (bot _ (Finset.mem_univ _))))
    change a≤mass _ at at'
    rw [botEq] at at'
    linarith

/-- The exact weak acceptance decision uses a strict count of bootstrap draws. -/
theorem le_left_iff (f : ι → ℝ) (x:ℝ) {a:ℝ}(lo:0<a)(hi:a≤1):
    x ≤ left f a ↔ mass (fun i=>f i<x)<a :=
  EmpiricalCalibration.le_tableQuantile_iff f lo hi x

/-- The exact strict comparison with the same lower quantile uses the inclusive count. -/
theorem lt_left_iff (f : ι → ℝ) (x:ℝ) {a:ℝ}(lo:0<a)(hi:a≤1):
    x < left f a ↔ mass (fun i=>f i≤x)<a :=by
  constructor
  · intro lt
    by_contra! n
    exact (not_le_of_gt lt) (csInf_le (adm f lo hi).2 (show x∈{t:ℝ|a≤mass (fun i=>f i≤t)} from n))
  · intro small
    obtain ⟨v,vx,h⟩:=EmpiricalCalibration.left_gap (fun i=> -f i) (-x)
    have h' (i): f i< -v → f i≤x := by intro hv;by_contra! hx;have z: -f i≤v:=(h i).mp (by linarith);linarith
    have vv:= (le_left_iff f (-v) lo hi).mpr ((EmpiricalCalibration.freq_mono h').trans_lt small)
    exact (show x< -v by linarith).trans_le vv

theorem left_le_iff (f:ι→ℝ)(x:ℝ){a:ℝ}(lo:0<a)(hi:a≤1):
    left f a ≤ x ↔ a ≤ mass (fun i=>f i≤x) := by
  simpa only [not_lt] using (lt_left_iff f x lo hi).not

theorem left_lt_iff (f:ι→ℝ)(x:ℝ){a:ℝ}(lo:0<a)(hi:a≤1):
    left f a < x ↔ a ≤ mass (fun i=>f i<x) := by
  simpa only [not_le,not_lt] using (le_left_iff f x lo hi).not

end SelfNormalized.FiniteEmpiricalQuantile
