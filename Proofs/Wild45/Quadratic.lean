import Wild45.Refresh
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
theorem projection_integral (ν : ProbabilityMeasure ℝ) (i : Fin n) {f : ℝ → ℝ}
    (fm : Measurable f) (fi : Integrable f (ν:Measure ℝ)) :
    Integrable (fun y => f (y i)) (sample ν n) ∧
    (∫ y, f (y i) ∂sample ν n) = ∫ w, f w ∂(ν:Measure ℝ) := by
  have r := sample_row_preserving ν i
  have e := integral_map (μ:=sample ν n) r.measurable.aemeasurable fm.aestronglyMeasurable
  rw [r.map_eq] at e
  exact ⟨(r.integrable_comp fm.aestronglyMeasurable).mpr fi,e.symm⟩

theorem square_mean (ν : ProbabilityMeasure ℝ) (a : Fin n → ℝ) (f : ℝ → ℝ)
    (fm : Measurable f) (fi : Integrable (fun z => f z ^ 2) (ν:Measure ℝ)) :
    let e := ∫ z,f z ∂(ν:Measure ℝ)
    let g := fun w : Fin n → ℝ => ∑ j,a j*f (w j)
    let L := fun w => (g w - (∑ j,a j)*e)^2
    Integrable L (sample ν n) ∧ (∫ w, L w ∂sample ν n) ≤
      (∑ j,a j^2)*(∫ z,f z^2 ∂(ν:Measure ℝ)) := by
  intro e g L
  let μ := sample ν n
  let G := fun (i : Fin n) (w : Fin n → ℝ) => a i * f (w i)
  have fm2 : MemLp f 2 (ν:Measure ℝ) := (memLp_two_iff_integrable_sq fm.aestronglyMeasurable).mpr fi
  have j (i : Fin n) := projection_integral ν i (fm.pow_const (2:ℕ)) fi
  have g2 (i : Fin n) : MemLp (G i) 2 μ := by
    apply (memLp_two_iff_integrable_sq (show Measurable (G i) by unfold G;fun_prop).aestronglyMeasurable).mpr
    simp only [G,mul_pow]
    exact (j i).1.const_mul _
  have ind0 : iIndepFun (fun (i:Fin n) (w:Fin n→ℝ) => w i) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
    change μ.map id = _
    rw [Measure.map_id]
    change Measure.pi (fun _:Fin n => (ν:Measure ℝ)) = _
    exact congrArg Measure.pi (funext fun i => (sample_row_preserving ν i).map_eq.symm)
  have ind : iIndepFun G μ := ind0.comp (fun i z => a i * f z) (fun i => measurable_const.mul fm)
  have bd (i : Fin n) : variance (G i) μ ≤ a i ^ 2 * (∫ z,f z ^ 2 ∂(ν:Measure ℝ)) := by
    rw [variance_def' (g2 i)]
    apply sub_le_self _ (sq_nonneg _) |>.trans
    simp only [G,Pi.pow_apply,mul_pow,μ]
    rw [integral_const_mul,(j i).2]
  let S : (Fin n → ℝ) → ℝ := ∑ i, G i
  have se : S = g := by ext w; simp [S,g,G]
  have s2 : MemLp S 2 μ := memLp_finset_sum' _ (fun i _ => g2 i)
  have vs : variance S μ = ∑ i, variance (G i) μ :=
    IndepFun.variance_sum (fun i _ => g2 i) (fun i _ j _ h => ind.indepFun h)
  have em : (∫ w,S w ∂μ) = (∑ j,a j)*e := by
    simp only [S,Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (g2 i).integrable one_le_two),sum_mul]
    apply sum_congr rfl
    intro i _
    unfold G
    unfold μ e
    rw [integral_const_mul,(projection_integral ν i fm (fm2.integrable one_le_two)).2]
  change Integrable (fun w => (g w - _ )^2) μ ∧ (∫ w,(g w-_)^2 ∂μ) ≤ _
  rw [←se,←em]
  refine ⟨(s2.sub (memLp_const _)).integrable_sq,?_⟩
  rw [←variance_eq_integral s2.aestronglyMeasurable.aemeasurable,vs,sum_mul]
  exact sum_le_sum fun i _ => bd i

end Wild45
