import RescaleLiftGap
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SelfNormalized.EmpiricalStandardClass
open Experiments Specification FractionalClass SharpArbitraryMarks EmpiricalRankEvents

theorem scale_eq (P : RowLaw 1) {r A : ℝ} (h0 : 0≤r) (h1 : r≤1)
    (hm : (P:Measure _).map (fun x : Vec 1=>x 0)=SharpArbitraryMarks.component r A 1) :
    scaleLaw (fun _=>1/FractionalClass.sigma r A) P = FractionalClass.stdRow 1 r A h0 h1 := by
  let e := fun x : Vec 1 => x 0
  let g := fun x : ℝ => (fun _ : Fin 1 => x)
  have em : Measurable e := measurable_pi_apply 0
  have gm : Measurable g := measurable_pi_lambda _ fun _ => measurable_id
  have ge : g ∘ e = id := by funext x i; change x 0=x i; rw [Subsingleton.elim i 0]
  have inj (μ ν : Measure (Vec 1)) (he : μ.map e=ν.map e) : μ=ν := by
    have h:=congrArg (Measure.map g) he
    simpa only [Measure.map_map gm em,ge,Measure.map_id] using h
  apply Subtype.ext
  apply inj
  change ((P : Measure _).map (units (fun _=>1/sigma r A))).map e = _
  rw [Measure.map_map em (units_measurable _)]
  change _=Measure.map (fun x:Vec 1=>x 0) _
  apply Eq.trans _ (evaluate (A:=A) h0 h1 (0:Fin 1)).map_eq.symm
  have he : e ∘ units (fun _=>1/sigma r A)=(fun x:ℝ=>x/sigma r A) ∘ e := by
    funext x;change 1/sigma r A*x 0=x 0/sigma r A;ring
  rw [he,←Measure.map_map (show Measurable (fun x:ℝ=>x/sigma r A) by fun_prop) em]
  change ((P : Measure _).map (fun x:Vec 1=>x 0)).map (fun x:ℝ=>x/sigma r A) = _
  rw [hm]
  simp [SharpArbitraryMarks.component,FractionalClass.stdScalar]

theorem admissible {r A q : ℝ} (hq:2<q) (hA:1≤A) (h0:0≤r) (h1:r≤1) (hr:r*A^q≤1) :
    standardRows (stdRow 1 r A h0 h1) ∧
    momentBound (stdRow 1 r A h0 h1) q ((2:ℝ)^q*(SharpArbitraryMarks.gaussianAbsolute q+1)) ∧
    SharpArbitraryMarks.hasSmoothSymmetricMarginals (stdRow 1 r A h0 h1) ∧ 1/2≤1/sigma r A := by
  refine ⟨standardized_row h0 h1,?_,?_,?_⟩
  · intro i
    have h := evaluate (A:=A) h0 h1 i
    have hm := component_moment h0 h1 A (show 0<q by linarith) (sigma_ge_one (A:=A) h0)
    change Integrable (fun x:ℝ=>|x|^q) (stdScalar r A) ∧ _ at hm
    have mf : Measurable (fun x:ℝ=>|x|^q) := continuous_abs.measurable.pow_const q
    refine ⟨(h.integrable_comp mf.aestronglyMeasurable).mpr hm.1,?_⟩
    have eq := integral_map (μ:=((stdRow 1 r A h0 h1):Measure _)) h.measurable.aemeasurable mf.aestronglyMeasurable
    rw [h.map_eq] at eq
    change (∫ x:ℝ,|x|^q ∂stdScalar r A)=(∫x:Vec 1,|x i|^q ∂(stdRow 1 r A h0 h1:Measure _)) at eq
    rw [←eq]
    apply hm.2.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_of_nonneg (by linarith : 0≤A)]
    linarith
  · refine ⟨FractionalClass.scalarDensity r A,FractionalClass.density_smooth r A,FractionalClass.density_even r A,?_⟩
    change Measure.pi (fun _:Fin 1=>stdScalar r A)=_
    rw [FractionalClass.density_witness h0 h1]
  · have ha := rpow_le_rpow_of_exponent_le hA hq.le
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,rpow_natCast] at ha
    have hs:=sigma_sq (A:=A) h0
    have sp:=zero_lt_one.trans_le (sigma_ge_one (A:=A) h0)
    apply (le_div_iff₀ sp).mpr
    nlinarith [mul_le_mul_of_nonneg_left ha h0]
end SelfNormalized.EmpiricalStandardClass
#print axioms SelfNormalized.EmpiricalStandardClass.scale_eq
#print axioms SelfNormalized.EmpiricalStandardClass.admissible
