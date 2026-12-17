import HD44.Six
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

/- Gaussian characteristic functions from the project's Section812Decomp
and Section812Exceed, with the row index explicitly finite. -/
abbrev stdPi (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => gaussianReal 0 1
section
open Complex
theorem std_cf (c : ℝ) :
    ∫ x, cexp ((c * x : ℝ) * I) ∂(gaussianReal 0 1) = cexp (-((c ^ 2 : ℝ) : ℂ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at h
  push_cast at h ⊢
  rw [h]; congr 1; ring

theorem pi_gauss_cf {m : Type*} [Fintype m] (c : m → ℝ) :
    ∫ ξ, cexp ((∑ l, c l * ξ l : ℝ) * I) ∂(Measure.pi fun _ : m => gaussianReal 0 1) =
      cexp (-((∑ l, c l ^ 2 : ℝ) : ℂ) / 2) := by
  have e : ∀ ξ : m → ℝ, cexp ((∑ l, c l * ξ l : ℝ) * I) = ∏ l, cexp ((c l * ξ l : ℝ) * I) :=
    fun ξ => by rw [← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
  simp_rw [e]
  have hprod : ∫ ξ : m → ℝ, ∏ l, cexp ((c l * ξ l : ℝ) * I)
      ∂(Measure.pi fun _ : m => gaussianReal 0 1) =
      ∏ l, ∫ x, cexp ((c l * x : ℝ) * I) ∂(gaussianReal 0 1) := by
    let ms : ∀ _ : m, MeasureSpace ℝ := fun _ => ⟨gaussianReal 0 1⟩
    exact @integral_fintype_prod_eq_prod ℂ _ m _ (fun _ => ℝ)
      (fun l x => cexp ((c l * x : ℝ) * I)) ms
      (fun _ => inferInstanceAs (SigmaFinite (gaussianReal 0 1)))
  rw [hprod]
  simp_rw [std_cf]
  rw [← Complex.exp_sum]; congr 1; push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]; congr 1; funext l; ring

theorem lin_law (c : Fin p → ℝ) :
    (stdPi (Fin p)).map (fun g => ∑ m, c m * g m) =
      gaussianReal 0 ⟨∑ m, c m ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
  have hm : Measurable fun g : Fin p → ℝ => ∑ m, c m * g m :=
    Finset.measurable_sum _ fun m _ => measurable_const.mul (measurable_pi_apply m)
  haveI : IsProbabilityMeasure ((stdPi (Fin p)).map (fun g => ∑ m, c m * g m)) :=
    isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).aestronglyMeasurable]
  have e : ∀ g : Fin p → ℝ, cexp (t * (∑ m, c m * g m : ℝ) * I) =
      cexp ((∑ m, (t * c m) * g m : ℝ) * I) := fun g => by
    congr 1; push_cast; rw [Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [e]
  rw [pi_gauss_cf]
  congr 1; push_cast
  simp only [mul_pow, ← Finset.mul_sum]
  ring


end
def linCol (x : Rows n p) (j : Fin p) (z : Fin n → ℝ) :=
  (∑ i,z i*x i j) / columnNorm x j
theorem col_law (x : Rows n p) (j : Fin p) (nz : columnNorm x j ≠ 0) :
    (stdPi (Fin n)).map (linCol x j) = gaussianReal 0 1 := by
  let c := fun i => x i j / columnNorm x j
  have h : ∑ i,c i^2 = 1 := by
    simp only [c,div_pow,←sum_div]
    apply (div_eq_one_iff_eq (pow_ne_zero 2 nz)).mpr
    unfold columnNorm;rw [Real.sq_sqrt (by positivity)]
  have e : linCol x j = fun z => ∑ i,c i*z i := by
    funext z;unfold linCol c;rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
  rw [e,lin_law]
  congr 1
  exact Subtype.ext h
def gaussTail (s : ℝ) := (gaussianReal 0 1).real {x | s < |x|}

theorem tail_one (x : Rows n p) (j : Fin p) (nz : columnNorm x j ≠ 0) (s : ℝ) :
    (stdPi (Fin n)).real {z|s < |linCol x j z|} = gaussTail s := by
  have ms : Measurable (linCol x j) := by unfold linCol;fun_prop
  have e : MeasurableSet {z : ℝ | s < |z|} := measurableSet_lt measurable_const measurable_id.abs
  simpa only [gaussTail] using (show MeasurePreserving (linCol x j)
    (stdPi (Fin n)) (gaussianReal 0 1) from ⟨ms,col_law x j nz⟩).measureReal_preimage e.nullMeasurableSet

end HD44.Six
