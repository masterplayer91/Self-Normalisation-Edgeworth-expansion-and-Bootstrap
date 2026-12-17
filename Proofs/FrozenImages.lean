import SmoothEmpiricalRate
import AllOrderImage
open MeasureTheory Set Finset Function
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open EmpiricalCalibration
variable {E Ω V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable [MeasurableSpace Ω] [MeasurableSpace V]

/-- Condition on the retained-row labels and all frozen observations.
The resulting fitted probability is an average of moving images, each with
its own chart and translations. The estimate avoids differentiating this
average. The data distribution of the frozen part can have heavy tails. -/
theorem conditional_images_row_jet (μ:Measure Ω) [IsProbabilityMeasure μ]
    (m:Marks Ω E) (me:MeasMarks m) (P G:Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (mp:μ.map (m.r true)=P) (mg:μ.map (m.r false)=G)
    (mt:MatchedPrimitives μ m) (iJ:∀a,Integrable (m.J a) μ)
    (n k:ℕ) (kn:k≤n) (A:Set E) (ma:MeasurableSet A) (x:E)
    {δ H:ℝ} (dp:0≤δ) (hp:0≤H)
    (ν:ℕ→Measure V) [∀j,IsProbabilityMeasure (ν j)]
    (F:ℕ→V→E→ℝ) (joint:∀j,Measurable (Function.uncurry (F j)))
    (fb:∀j θ y,|F j θ y|≤1)
    (cl:∀j,j+k≤n →∀y,|(mixed P G (n-k) j (indicatorTest A ma)).value y -
        ∫θ,F j θ y ∂(ν j)|≤δ)
    (reg:∀j,j+k≤n → ∀ᵐ θ ∂(ν j), ContDiff ℝ (3*k:ℕ) (F j θ) ∧
          ∀l≤3*k,∀y,‖iteratedFDeriv ℝ l (F j θ) y‖≤H):
    |(Measure.pi (fun _:Fin n=>P)).real {y|x+∑i,y i∈A}-
      ∑j ∈ range k,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] (indicatorTest A ma))).value x|
      ≤ (n.choose k:ℝ)*(2^k*δ+H*(∫y,m.Jsum y ∂μ)^k) := by
  have jp : 0≤∫y,m.Jsum y ∂μ:=integral_nonneg m.Jsum_nonneg
  apply replacement_from_continuations P G A ma n k kn x _ _ dp (by positivity)
  intro j jn
  let f:E→ℝ:=fun y=>∫θ,F j θ y ∂(ν j)
  have mf:Measurable f:=(joint j).stronglyMeasurable.integral_prod_left'.measurable
  let S:Test E:={value:=f,meas:=mf,bounded:=⟨1,fun y=>by
    have h:=norm_integral_le_of_norm_le_const (μ:=ν j) (f:=fun θ=>F j θ y) (C:=1)
      (ae_of_all _ fun θ=>by simpa only [Real.norm_eq_abs] using fb j θ y)
    simpa only [f,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using h⟩}
  refine ⟨S,cl j jn,?_⟩
  rw [primitive_defect_eq μ m me P G mp mg]
  change |(rowDiff μ m.r)^[k] (fun y=>∫θ,F j θ y ∂(ν j)) x| ≤ _
  rw [param_iter_integral μ (ν j) m.r me.r (joint j) (fun _=>1) (integrable_const _) (fb j) k x]
  have av:∀ᵐθ ∂(ν j), ‖(rowDiff μ m.r)^[k] (F j θ) x‖ ≤ H*(∫y,m.Jsum y ∂μ)^k := by
    filter_upwards [reg j jn] with θ h
    rw [Real.norm_eq_abs]
    exact actual_iter_primitive μ m me mt iJ k hp (jet_of_frechet h.1 h.2) x
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const av
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.conditional_images_row_jet
