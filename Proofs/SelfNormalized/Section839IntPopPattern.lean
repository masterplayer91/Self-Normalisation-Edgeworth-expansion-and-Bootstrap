import SelfNormalized.Section839IntPopFlipCost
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
set_option maxHeartbeats 1200000

open Set EvenFit.Moving
variable {f:Vec p→ℝ}
set_option maxHeartbeats 2500000

open Classical in
def tangentRetained (Y:Vec p→ℝ) (r s:ℝ) (x:Rows n p) :=
  univ.filter fun j=>s<adjusted n (s/(2*√n)) j Y x ∧
    ∀i, Y (x i)^2 ≤ r^2*(n:ℝ)^2/(logSize n p)^3 ∧ |x i j|≤r*√n/√(logSize n p)

theorem tangentRetained_meas (ym:Measurable Y) (r s:ℝ) (J:Finset (Fin p)):
    MeasurableSet ((tangentRetained (n:=n) Y r s) ⁻¹' {J}) := by
  let X:=tangentRetained (n:=n) Y r s
  have em:Measurable (empirical (n:=n) Y):=by unfold empirical;fun_prop
  have m(j:Fin p):MeasurableSet {x:Rows n p|j∈X x}:=by
    simp only [X,tangentRetained,mem_filter,Finset.mem_univ,true_and,Set.setOf_and,Set.setOf_forall]
    apply MeasurableSet.inter
    · apply measurableSet_lt measurable_const
      exact adjusted_meas _ _ _ ym
    apply MeasurableSet.iInter;intro i
    exact (measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const)
  have eq:X ⁻¹' {J} = ⋂ j:Fin p, {x:Rows n p| j∈X x ↔ j∈J}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq,Finset.ext_iff]
  change MeasurableSet (X ⁻¹' {J})
  rw [eq]
  apply MeasurableSet.iInter;intro j
  by_cases jn:j∈J
  · simpa only [jn,iff_true] using m j
  · simpa only [jn,iff_false] using (m j).compl


theorem pattern_equal {x:Rows n p} (hx:x∉flipEvent n Y s r):
    retained Y (√(logSize n p)) r s x = tangentRetained Y r s x:=by
  have e:√(logSize n p)*empirical Y x=shift n Y x:=by unfold shift empirical;ring
  ext j
  simp only [retained,tangentRetained,mem_filter,Finset.mem_univ,true_and,e]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨?_,b⟩
    by_contra! no
    exact hx ⟨j,fun i=>(b i).2,Or.inl ⟨sub_pos.mpr a,sub_nonpos.mpr no⟩⟩
  · rintro ⟨a,b⟩
    refine ⟨?_,b⟩
    by_contra! no
    exact hx ⟨j,fun i=>(b i).2,Or.inr ⟨sub_nonpos.mpr no,sub_pos.mpr a⟩⟩

theorem pattern_diff (μ:Measure (Rows n p)) [IsFiniteMeasure μ] (Y:Vec p→ℝ) (s r:ℝ):
    |μ.real {x|retained Y (√(logSize n p)) r s x = ∅} -
     μ.real {x|tangentRetained Y r s x = ∅}| ≤ μ.real (flipEvent n Y s r):=by
  let U:={x:Rows n p|retained Y (√(logSize n p)) r s x = ∅}
  let V:={x:Rows n p|tangentRetained Y r s x = ∅}
  let E:=flipEvent n Y s r
  have h:U⊆V∪E:=by
    intro x hx
    exact or_iff_not_imp_right.mpr (fun a=>(pattern_equal a).symm.trans hx)
  have g:V⊆U∪E:=by
    intro x hx
    exact or_iff_not_imp_right.mpr (fun a=>(pattern_equal a).trans hx)
  change |μ.real U-μ.real V| ≤ μ.real E
  have h₁:=(measureReal_mono h).trans (measureReal_union_le V E (μ:=μ))
  have h₂:=(measureReal_mono g).trans (measureReal_union_le U E (μ:=μ))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms pattern_diff
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
