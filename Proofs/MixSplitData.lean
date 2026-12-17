import MixSplitBasic
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {n i k : ℕ}

def replace (k : Fin n) (x : Rows n p) (y : Vec p) : Rows n p :=
  fun j => if j = k then y else x j

theorem replace_law (P : RowLaw p) (k : Fin n) :
    MeasurePreserving (fun z : Vec p × Rows n p => replace k z.2 z.1)
      ((P : Measure (Vec p)).prod (rawSample P n)) (rawSample P n) := by
  let μ := (P : Measure (Vec p))
  let g := fun z : Vec p × Rows n p => replace k z.2 z.1
  have gm : Measurable g := by
    apply measurable_pi_lambda; intro j
    by_cases h : j=k <;> simp [g,replace,h] <;> fun_prop
  refine ⟨gm, Eq.symm (Measure.pi_eq ?_)⟩
  intro S ms
  let T := fun j => if j=k then Set.univ else S j
  have eq : g ⁻¹' (Set.univ.pi S) = (S k) ×ˢ (Set.univ.pi T) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,g,replace,T]
    constructor
    · intro h
      refine ⟨by simpa using h k,?_⟩
      intro j
      by_cases hh : j=k
      · simp [hh]
      simpa [hh] using h j
    · rintro ⟨h,hh⟩ j
      by_cases e : j=k
      · subst j; simpa using h
      simpa [e] using hh j
  change ((μ.prod (rawSample P n)).map g) (Set.univ.pi S) = ∏ j, μ (S j)
  rw [Measure.map_apply gm (MeasurableSet.univ_pi ms),eq,Measure.prod_prod]
  unfold rawSample
  rw [Measure.pi_pi,← mul_prod_erase _ (fun j => μ (T j)) (mem_univ k),
    ← mul_prod_erase _ (fun j => μ (S j)) (mem_univ k)]
  rw [show T k = Set.univ by simp [T],measure_univ,one_mul]
  apply congrArg (fun v => μ (S k) * v)
  apply prod_congr rfl;intro j hj
  rw [show T j = S j from if_neg (mem_erase.mp hj).1]

theorem replace_count (L : ℝ) (ki : i ≤ k) (kn : k < n)
    (x : Rows n p) (y : Vec p) :
    badCount L i (replace ⟨k,kn⟩ x y) = badCount L i x := by
  unfold badCount
  apply sum_congr rfl
  intro j _
  by_cases h : j.val < i
  · have ne : j ≠ (⟨k,kn⟩ : Fin n) := by
      intro e
      have u : j.val = k := congrArg Fin.val e
      omega
    simp [replace,ne]
  simp [h]

theorem replace_part (kn : k < n) (x : Rows n p) (y : Vec p) :
    samplePart (k+1) (replace ⟨k,kn⟩ x y) = dataStep n y + samplePart k x := by
  let t : Fin n := ⟨k,kn⟩
  have each (j : Fin n) :
      (if j.val < k+1 then dataStep n (replace t x y j) else 0) =
        (if j=t then dataStep n y else 0) + (if j.val<k then dataStep n (x j) else 0) := by
    by_cases e : j=t
    · subst j; simp [replace,t]
    have ne : j.val ≠ k := fun hv => e (Fin.ext hv)
    have iff : j.val < k+1 ↔ j.val < k := by omega
    simp [replace,iff,e]
  change samplePart (k+1) (replace t x y) = _
  unfold samplePart
  simp_rw [each]
  rw [sum_add_distrib]
  simp

theorem sample_shift (P : RowLaw p) (L : ℝ) (ki : i ≤ k) (kn : k < n)
    (F : State p → ℝ) (mf : Measurable F) (bd : ∀ v, |F v| ≤ 1) :
    (∫ x : Rows n p in (manyBad L i)ᶜ, F (samplePart (k+1) x) ∂rawSample P n) =
      ∫ y, ∫ x : Rows n p in (manyBad L i)ᶜ,
        F (dataStep n y + samplePart k x) ∂rawSample P n ∂(P : Measure (Vec p)) := by
  let S := (manyBad (n:=n) (p:=p) L i)ᶜ
  let G := S.indicator (fun x => F (samplePart (k+1) x))
  have sm : MeasurableSet S := (manyBad_meas _ _).compl
  have gm : Measurable G := (mf.comp (sample_meas n _)).indicator sm
  have gi : Integrable G (rawSample P n) := by
    apply Integrable.indicator _ sm
    apply (integrable_const (1:ℝ)).mono' (mf.comp (sample_meas n _)).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]; exact bd _
  have mp := replace_law P (⟨k,kn⟩ : Fin n)
  have ii := (mp.integrable_comp gm.aestronglyMeasurable).mpr gi
  change (∫ x in S, F (samplePart (k+1) x) ∂rawSample P n) = _
  rw [← integral_indicator sm]
  change (∫ x, G x ∂rawSample P n) = _
  conv_lhs => rw [← mp.map_eq, integral_map mp.measurable.aemeasurable gm.aestronglyMeasurable]
  change (∫ z, (G ∘ (fun z : Vec p × Rows n p => replace ⟨k,kn⟩ z.2 z.1)) z
    ∂(P : Measure (Vec p)).prod (rawSample P n)) = _
  rw [integral_prod _ ii]
  apply integral_congr_ae; apply ae_of_all; intro y
  change _ = ∫ x in S, F (dataStep n y + samplePart k x) ∂rawSample P n
  rw [← integral_indicator sm]
  apply integral_congr_ae; apply ae_of_all; intro x
  change G (replace ⟨k,kn⟩ x y) = S.indicator _ x
  have eq : replace ⟨k,kn⟩ x y ∈ S ↔ x ∈ S := by
    simp only [S,manyBad,Set.mem_compl_iff, Set.mem_setOf_eq,replace_count L ki kn]
  unfold G
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem (eq.mpr h),Set.indicator_of_mem h,replace_part kn]
  · rw [Set.indicator_of_not_mem (mt eq.mp h),Set.indicator_of_not_mem h]

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.sample_shift
