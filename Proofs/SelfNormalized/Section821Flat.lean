import SelfNormalized.Section821Flip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

def flatSide (n:ℕ) (P:ProbabilityMeasure (Vec p)) (H:Table p) (a s:ℝ)
    (x:Rows n p):Prop :=
  ∀j,adjusted n (s/(2*√n)) j (marks n H P a) x≤s

def flatSet (n:ℕ) (P:ProbabilityMeasure (Vec p)) (H:Table p) (a s:ℝ):Set (Rows n p):=
  {x|flatSide n P H a s x ∧ flatSide n (law (negs p) P) H a s (rows (negs p) x)}

def flipSet (n:ℕ) (P:ProbabilityMeasure (Vec p)) (H:Table p) (a s:ℝ):Set (Rows n p):=
  {x|∃j,changed n (marks n H P a) s j x}

theorem flat_iff [NeZero n] [NeZero p] {x:Rows n p} (e:x∉flipSet n P H a s):
    flatSide n P H a s x ↔ ∀j,column x j+a*contraction H (gramDiff P x)≤s:=by
  unfold flatSide
  apply forall_congr'
  intro j
  have b:¬changed n (marks n H P a) s j x:=fun h=>e ⟨j,h⟩
  unfold changed touch at b
  rw [shift_full] at b
  constructor
  · intro d;exact le_of_not_gt fun g=>b (Or.inl ⟨sub_pos.mpr g,sub_nonpos.mpr d⟩)
  · intro d;exact le_of_not_gt fun g=>b (Or.inr ⟨sub_nonpos.mpr d,sub_pos.mpr g⟩)

theorem flat_event [NeZero n] [NeZero p] {x:Rows n p}
    (e:x∉flipSet n P H a s ∪ rows (negs p) ⁻¹' flipSet n (law (negs p) P) H a s):
    x∈flatSet n P H a s ↔ maximum .absolute x+a*contraction H (gramDiff P x)≤s:=by
  have d:=not_or.mp e
  have co(j:Fin p):column (rows (negs p) x) j= -column x j:=by
    simp [column,rows,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
  change (flatSide n P H a s x ∧ flatSide n (law (negs p) P) H a s (rows (negs p) x)) ↔ _
  rw [flat_iff d.1,flat_iff (x:=rows (negs p) x) (P:=law (negs p) P) d.2,
    neg_diff P x,←le_sub_iff_add_le,maximum_le_iff]
  simp_rw [co]
  constructor
  · intro h j
    change |column x j|≤_
    exact abs_le.mpr ⟨by linarith only [h.2 j],le_sub_iff_add_le.mpr (h.1 j)⟩
  · intro h
    apply And.intro <;> intro j
    · exact le_sub_iff_add_le.mp ((le_abs_self (column x j)).trans (h j))
    · exact le_sub_iff_add_le.mp ((neg_le_abs (column x j)).trans (h j))

/-- The two events are evaluated on exactly the same rows. -/
theorem flat_compare [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (H:Table p) (a s:ℝ):
    |shiftedCDF n P H a s-(sample P n).real (flatSet n P H a s)| ≤
      (sample P n).real (flipSet n P H a s)+
      (sample (law (negs p) P) n).real (flipSet n (law (negs p) P) H a s):=by
  let b:=negs p
  let Q:=law b P
  let X:Set (Rows n p):={x|maximum .absolute x+a*contraction H (gramDiff P x)≤s}
  let Y:=flatSet n P H a s
  let Z:=flipSet n P H a s ∪ rows b ⁻¹' flipSet n Q H a s
  have xy:X⊆Y∪Z:=by
    intro x hx
    by_cases h:x∈Z
    · exact Or.inr h
    exact Or.inl ((flat_event h).mpr hx)
  have yx:Y⊆X∪Z:=by
    intro x hx
    by_cases h:x∈Z
    · exact Or.inr h
    exact Or.inl ((flat_event h).mp hx)
  have pull:(sample P n).real (rows b ⁻¹' flipSet n Q H a s)≤(sample Q n).real (flipSet n Q H a s):=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law b P n).measure_preimage_le _)
  have v₁:=(measureReal_mono (μ:=sample P n) xy).trans (measureReal_union_le ..)
  have v₂:=(measureReal_mono (μ:=sample P n) yx).trans (measureReal_union_le ..)
  refine le_trans (b:=(sample P n).real Z) ?_ ((measureReal_union_le ..).trans (add_le_add le_rfl pull))
  change |(sample P n).real X-(sample P n).real Y|≤_
  exact abs_le.mpr ⟨by linarith only [v₂],by linarith only [v₁]⟩

end OrdinaryWildThreeHalves.EvenFit.Moving
