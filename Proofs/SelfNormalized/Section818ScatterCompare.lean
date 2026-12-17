import SelfNormalized.Section818ScatterCompareCoeff
import SelfNormalized.Section818ScatterComparePoint
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

open TwoSided FineStrip
open SelfNormalized.WildCube (wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
variable {p:ℕ} {c:ℝ}

/-- Deterministic transfer from the retained, recomputed self-normalized
distribution function to the retained strict tangent probability. Includes
flat columns, threshold ties and an empty set of retained columns. -/
theorem compare_screen [NeZero n] [NeZero p] (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p)
    {t:ℝ} (tn:0≤t):
    |wildCDF ν t (screen c x)-tangentCDF ν c x t| ≤
    ∑j∈keepColumns c x, ((sample ν n).real (failure (coeff x j) t)+
        (sample ν n).real (failure (-(coeff x j)) t)):=by
  let μ:=sample ν n
  let J:=keepColumns c x
  let E:=fun j=>failure (coeff x j) t ∪ failure (-(coeff x j)) t
  let F:=⋃j∈J,E j
  let A:={w:Vec n|maximum .absolute (resample (screen c x) w)≤t}
  let T:={w:Vec n|∀j∈J,|2*((∑i,resample x w i j)/√n)/(1+coordinateEmpiricalSquare j (resample x w))| < t}
  have eq(w:Vec n) (out:w∉F): w∈A ↔ w∈T:=by
    change maximum .absolute (resample (screen c x) w)≤t ↔ ∀j∈J,_
    rw [screened_event x w tn]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have away:w∉E j:=fun h=>out (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩)
    rw [column_id,off_failure (coeff x j) w tn away,sum_id,scatter_id]
  have sub:A⊆T∪F:=by
    intro w hw
    by_cases h:w∈F
    · exact Or.inr h
    · exact Or.inl ((eq w h).mp hw)
  have rev:T⊆A∪F:=by
    intro w hw
    by_cases h:w∈F
    · exact Or.inr h
    · exact Or.inl ((eq w h).mpr hw)
  have h:μ.real A≤μ.real T+μ.real F:=(measureReal_mono sub).trans (measureReal_union_le ..)
  have r:μ.real T≤μ.real A+μ.real F:=(measureReal_mono rev).trans (measureReal_union_le ..)
  change |μ.real A-μ.real T|≤_
  have q:|μ.real A-μ.real T|≤μ.real F:=abs_le.mpr ⟨by linarith only [r],by linarith only [h]⟩
  exact q.trans ((measureReal_biUnion_finset_le J E).trans
    (sum_le_sum (fun _ _=>measureReal_union_le ..)))

end OrdinaryWildThreeHalves.EvenFit.Scatter
