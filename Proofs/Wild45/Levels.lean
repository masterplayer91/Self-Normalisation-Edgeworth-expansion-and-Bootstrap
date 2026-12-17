import Wild45.Class
import Wild45.Rules
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


open Set
/- Scalar normal calculus used in Section 3. -/
def pdf : ℝ → ℝ := gaussianPDFReal 0 1

def Φ (x : ℝ) : ℝ := ((gaussianReal 0 1) (Iic x)).toReal

theorem cdf_eq_integral (x : ℝ) : Φ x = ∫ t in Iic x, pdf t := by
  unfold Φ pdf
  rw [gaussianReal_apply_eq_integral _ (by norm_num : (1 : NNReal) ≠ 0)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg 0 1 t)

theorem pdf_closed (x : ℝ) :
    pdf x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2)/2) := by
  simp [pdf, gaussianPDFReal]

theorem pdf_derivative (x : ℝ) :
    HasDerivAt pdf (-x * pdf x) x := by
  have he : HasDerivAt (fun t : ℝ => -(t ^ 2)/2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 2) using 1; simp; ring
  have h := he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  · funext y; exact pdf_closed y
  · rw [pdf_closed]; ring

theorem cdf_derivative (x : ℝ) : HasDerivAt Φ (pdf x) x := by
  have hf : Integrable pdf := integrable_gaussianPDFReal 0 1
  have hc : Continuous pdf := continuous_iff_continuousAt.mpr fun t => (pdf_derivative t).continuousAt
  have eq : Φ = fun y => (∫ t in (0:ℝ)..y, pdf t) + Φ 0 := by
    funext y
    rw [cdf_eq_integral, cdf_eq_integral]
    have h := intervalIntegral.integral_Iic_sub_Iic (a := (0:ℝ)) (b := y) hf.integrableOn hf.integrableOn
    linarith
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem pos_pdf (t : ℝ) : 0 < pdf t := gaussianPDFReal_pos _ _ _ (by norm_num)

theorem absolute_level {t : ℝ} (ht : 0 ≤ t) : G t = 2 * Φ t - 1 := by
  have eq : N01.real (Ici (-t)) = N01.real (Iic t) := by
    have re : N01.map (fun z => -z) = N01 := by simpa [N01] using reflected 0
    have me := map_measureReal_apply (μ:=N01) (by fun_prop : Measurable (fun z : ℝ => -z))
      (measurableSet_Iic (a:=t))
    rw [re, show (fun z : ℝ => -z) ⁻¹' Iic t = Ici (-t) by
      ext z; simp only [mem_preimage,mem_Iic,mem_Ici]; constructor <;> intro h <;> linarith] at me
    exact me.symm
  have u : Iic t ∪ Ici (-t) = (univ : Set ℝ) := by
    ext z
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    by_cases h : z ≤ t
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have v : Iic t ∩ Ici (-t) = {z | |z| ≤ t} := by
    ext z; simp [abs_le,and_comm]
  have e := measureReal_union_add_inter (μ:=N01) (s:=Iic t) (measurableSet_Ici (a:=-t))
  rw [u,v,show N01.real univ = 1 by simp,eq] at e
  change N01.real {z | |z| ≤ t} = 2*N01.real (Iic t) - 1
  linarith

theorem median : Φ 0 = 1/2 := by
  have h : G 0 = 0 := by
    have s : {z : ℝ | |z| ≤ 0} = {0} := by ext; simp
    unfold G
    rw [s,measureReal_def,gaussianReal_absolutelyContinuous 0 (by norm_num : (1:ℝ≥0) ≠ 0)
      (show volume ({0} : Set ℝ) = 0 from measure_singleton _)]
    simp
  linarith [absolute_level (le_refl (0:ℝ))]

theorem attain (l : 1/2 < a) (u : a < 1) : ∃ t : ℝ, 0 < t ∧ Φ t = a := by
  have h : Tendsto Φ atTop (𝓝 1) := by
    have s := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop N01)
    simpa [Φ,N01,Function.comp_def] using s
  obtain ⟨v,hv,ha⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.eventually (lt_mem_nhds u))).exists
  have ct : Continuous Φ := continuous_iff_continuousAt.mpr fun t => (cdf_derivative t).continuousAt
  obtain ⟨t,ht,te⟩ := intermediate_value_Icc hv.le ct.continuousOn
    (show a ∈ Icc (Φ 0) (Φ v) from ⟨median.trans_le l.le,ha.le⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,te⟩
  rintro rfl
  linarith [median]

def level (T : Target) (t : ℝ) : ℝ :=
  match T with
  | .upper => Φ t
  | .absolute => G t

theorem level_attain (T : Target) (l : 1/2 < a) (u : a < 1) :
    ∃ t : ℝ, 0 < t ∧ level T t = a := by
  cases T with
  | upper => exact attain l u
  | absolute =>
    obtain ⟨t,tp,e⟩ := attain (a:=(1+a)/2) (by linarith) (by linarith)
    exact ⟨t,tp,(absolute_level tp.le).trans (by linarith)⟩

theorem choose_level (ep : 0 < η) (eu : η < 1/2) (T : Target) (f : ℝ → ℝ)
    (unique : ∀ s t, 0 < s → 0 < t → f s = 0 → f t = 0 → s = t) :
    ∃ t : ℝ, 0 < t ∧ level T t ∈ Ioo η (1-η) ∧ f t ≠ 0 := by
  obtain ⟨s,sp,se⟩ := level_attain T (a:=(2-η)/3) (by linarith) (by linarith)
  obtain ⟨t,tp,te⟩ := level_attain T (a:=(3-2*η)/4) (by linarith) (by linarith)
  by_cases hs : f s = 0
  · refine ⟨t,tp,⟨by linarith,by linarith⟩,fun ht => ?_⟩
    rw [unique _ _ sp tp hs ht] at se
    linarith
  · exact ⟨s,sp,⟨by linarith,by linarith⟩,hs⟩

end Wild45
#print axioms Wild45.choose_level
