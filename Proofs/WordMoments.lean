import WordsRadial

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk
open Specification

theorem det_row_coefficient (a b:ℂ) (d:ℕ) :
    diskCoeff (fun z:ℂ=>Complex.exp (z*a+z^2*b)) 1 d =
      ∑' h:rowDegree d,a^h.val.1/h.val.1.factorial*(b^h.val.2/h.val.2.factorial) := by
  let μ:Measure Unit:=Measure.dirac ()
  have e := row_cauchy_coefficient μ (fun _=>a) (fun _=>b) measurable_const measurable_const (‖a‖+‖b‖)
      (by positivity) (ae_of_all _ (fun _=>⟨by linarith [norm_nonneg b],by linarith [norm_nonneg a]⟩))
      (R:=(1:ℝ≥0)) (by norm_num) d
  simpa [μ,markedRowCoefficient] using e

theorem expected_row_coefficient {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (A B:Ω→ℂ) (ha:Measurable A) (hb:Measurable B) (K:ℝ) (hk:0≤K)
    (bd:∀ᵐ x ∂μ,‖A x‖≤K ∧ ‖B x‖≤K) (d:ℕ) :
    markedRowCoefficient μ A B d =
      ∫x,diskCoeff (fun z:ℂ=>Complex.exp (z*A x+z^2*B x)) 1 d ∂μ := by
  simp_rw [det_row_coefficient]
  change (∑'h:rowDegree d,_) = _
  simp only [tsum_fintype]
  rw [integral_finset_sum]
  intro h _
  apply (integrable_const (μ:=μ) ((K^h.val.1*‖(h.val.1.factorial:ℂ)⁻¹‖)*(K^h.val.2*‖(h.val.2.factorial:ℂ)⁻¹‖))).mono'
    (((ha.pow_const _).div_const _).mul ((hb.pow_const _).div_const _)).aestronglyMeasurable
  filter_upwards [bd] with x hx
  simp only [div_eq_mul_inv,norm_mul,norm_pow]
  gcongr <;> first | exact hx.1 | exact hx.2

def projectSlots {Ω:Type*} {p:ℕ} (X:Ω→Slot p→ℝ) (z:Slot p→ℂ) (isSquare:Bool) (x:Ω) :=
  ∑ i:Fin p,let j:Slot p:=if isSquare then .inr i else .inl i
            z j*(X x j:ℂ)

def rowMomentWord {Ω:Type*} [MeasurableSpace Ω] {p k:ℕ} (μ:Measure Ω) (X:Ω→Slot p→ℝ) (w:Fin k→Slot p) : ℝ :=
  (∫x,∏j,X x (w j) ∂μ)/k.factorial

/-- Correct multiplicities in the word representation of the scalar
quadratically marked row, under the actual probability law on the data. -/
theorem expected_word_layer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    {p:ℕ} (X:Ω→Slot p→ℝ) (hx:∀i,Measurable fun x=>X x i) (K:ℝ) (hk:0≤K)
    (bx:∀ᵐ x ∂μ,∀i,‖X x i‖≤K) (z:Slot p→ℂ) (d:ℕ) :
    markedRowCoefficient μ (projectSlots X z false) (projectSlots X z true) d =
      ∑ w:AllWords (Slot p) d,if totalDegree degree w.2=d then
         (rowMomentWord μ X w.2:ℂ)*(∏j,z (w.2 j)) else 0 := by
  classical
  let A:=projectSlots X z false
  let B:=projectSlots X z true
  let H:=∑j:Slot p,‖z j‖*K
  have m (b:Bool) : Measurable (projectSlots X z b) := by
    unfold projectSlots;apply Finset.measurable_sum;intro i _
    exact (Complex.continuous_ofReal.measurable.comp (hx _)).const_mul _
  have br (b:Bool) (x:Ω) (hxx:∀i,‖X x i‖≤K) : ‖projectSlots X z b x‖≤H := by
    unfold projectSlots H
    apply (norm_sum_le ..).trans
    rw [Fintype.sum_sum_type]
    cases b
    · refine (Finset.sum_le_sum ?_).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) hk)))
      intro i _;simp only [Bool.false_eq_true,if_false,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hxx _) (norm_nonneg _)
    · refine (Finset.sum_le_sum ?_).trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) hk)))
      intro i _;simp only [if_true,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hxx _) (norm_nonneg _)
  let term := fun (w:AllWords (Slot p) d) (x:Ω)=>if totalDegree degree w.2=d then
        wordValueAt (fun j=>z j*(X x j:ℂ)) w.2 else 0
  have point (x:Ω):
    diskCoeff (fun v:ℂ=>Complex.exp (v*A x+v^2*B x)) 1 d = ∑w:AllWords (Slot p) d,term w x := by
    have id (v:ℂ) : v*A x+v^2*B x=finitePolynomial (fun j=>z j*(X x j:ℂ)) degree v := by
      unfold finitePolynomial A B projectSlots
      rw [Fintype.sum_sum_type]
      simp only [degree,Sum.elim_inl,Sum.elim_inr,if_true,Bool.false_eq_true,if_false,pow_one,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    simp_rw [id]
    exact scalar_ordered_word_layer _ degree (by rintro (i|i) <;> norm_num [degree]) (R:=(1:ℝ≥0)) (by norm_num) d
  have h:=expected_row_coefficient μ A B (m false) (m true) H
      (Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) hk)
      (bx.mono (fun x b=>⟨br false x b,br true x b⟩)) d
  rw [h]
  simp_rw [point]
  let g := fun (w:AllWords (Slot p) d) x=>∏j,X x (w.2 j)
  have ig (w:AllWords (Slot p) d):Integrable (g w) μ := by
    apply (integrable_const (μ:=μ) (K^w.1.val)).mono' (Finset.measurable_prod _ (fun j _=>hx _)).aestronglyMeasurable
    filter_upwards [bx] with x hb
    rw [norm_prod]
    simpa using (Finset.prod_le_prod (s:=Finset.univ) (fun j _=>norm_nonneg (X x (w.2 j))) (fun j _=>hb (w.2 j)))
  let L := fun (w:AllWords (Slot p) d)=>if totalDegree degree w.2=d then (∏j,z (w.2 j))/(w.1.val.factorial:ℂ) else 0
  have rep (w:AllWords (Slot p) d) (x:Ω):term w x=L w*(g w x:ℂ) := by
    by_cases e:totalDegree degree w.2=d <;> simp [term,L,g,e,wordValueAt,Finset.prod_mul_distrib,Complex.ofReal_prod] <;> ring
  simp_rw [rep]
  rw [integral_finset_sum _ (fun w _=>(ig w).ofReal.const_mul _)]
  apply Finset.sum_congr rfl;intro w _
  rw [integral_const_mul,integral_complex_ofReal]
  by_cases e:totalDegree degree w.2=d <;> simp [e,L,g,rowMomentWord] <;> ring
end SelfNormalized.ProjectionDisk
