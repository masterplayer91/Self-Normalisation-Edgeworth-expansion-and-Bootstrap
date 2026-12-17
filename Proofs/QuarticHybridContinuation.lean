import SmoothEmpiricalRate
import TranslationAverage
open MeasureTheory Set Finset Function
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open EmpiricalCalibration OrdinaryCLT
variable {E Ω:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
variable [MeasurableSpace Ω]
/-- Error and bounds on every derivative of the regularized translated test. -/
def RegularApprox (r:ℕ)(e H:ℝ)(f:Test E):Prop:=
  ∃g:Test E,(∀x,|f.value x-g.value x|≤e) ∧ ContDiff ℝ r g.value ∧
    ∀i≤r,∀x,‖iteratedFDeriv ℝ i g.value x‖≤H

theorem regular_approx_step (Q:Measure E)[IsProbabilityMeasure Q]{r:ℕ}{e H:ℝ}{f:Test E}
    (reg:RegularApprox r e H f):RegularApprox r e H (step Q f):=by
  obtain ⟨g,cl,sm,bd⟩:=reg
  obtain ⟨s,b⟩:=translate_average Q r H g.value sm bd
  refine ⟨step Q g,?_,s,b⟩
  intro x
  change |(∫y,f.value (x+y) ∂Q)-(∫y,g.value (x+y) ∂Q)|≤e
  have hf:Integrable (fun y=>f.value (x+y)) Q:=f.integrable_comp Q (measurable_const.add measurable_id)
  have hg:Integrable (fun y=>g.value (x+y)) Q:=g.integrable_comp Q (measurable_const.add measurable_id)
  rw [←integral_sub hf hg]
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=Q) (f:=fun y=>f.value (x+y)-g.value (x+y))
      (C:=e) (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using cl (x+y)))

theorem regular_approx_iterate (Q:Measure E)[IsProbabilityMeasure Q]{r:ℕ}{e H:ℝ}{f:Test E}
    (reg:RegularApprox r e H f)(m:ℕ):RegularApprox r e H ((step Q)^[m] f):=by
  induction m with
  | zero=>exact reg
  | succ m ih=>rw [iterate_succ_apply'];exact regular_approx_step Q ih

/-- Every leave-k-out hybrid contains a pure original or pure reference block
of size at least half of its remaining rows. Arbitrary translations by the
minority block preserve both the approximation cost and all jet bounds. -/
theorem regular_mixed_of_pure_blocks (P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    {r n k:ℕ}{e H:ℝ}(f:Test E)
    (pr:∀m:ℕ,n-k≤2*m→m≤n-k→RegularApprox r e H ((step P)^[m] f))
    (gr:∀m:ℕ,n-k≤2*m→m≤n-k→RegularApprox r e H ((step G)^[m] f)):
    ∀j:ℕ,j+k≤n→RegularApprox r e H (mixed P G (n-k) j f):=by
  intro j jn
  by_cases big:n-k≤2*j
  · let com:Function.Commute (step P) (step G):=step_comm P G
    rw [mixed,(com.iterate_iterate j (n-k-j)) f]
    exact regular_approx_iterate G (pr j big (by omega)) _
  · exact regular_approx_iterate P (gr (n-k-j) (by omega) (by omega)) _

/-- Sixth moments bound the complete four-defect remainder for the same-sample
shifted fitted event once the two pure-block translated tests have been
regularized. No approximation of intermediate hybrid row laws is required. -/
theorem sixth_moment_pure_blocks (μ:Measure Ω)[IsProbabilityMeasure μ]
    (m:Marks Ω E)(me:MeasMarks m)(P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (mp:μ.map (m.r true)=P)(mg:μ.map (m.r false)=G)
    (mt:MatchedPrimitives μ m)(iJ:∀a,Integrable (m.J a) μ)
    (W:Ω→ℝ)(wp:∀x,0≤W x)(wi:∀j:ℕ,j≤6→Integrable (fun x=>W x^j) μ)
    (n:ℕ)(nn:4≤n)(A:Set E)(ma:MeasurableSet A)(x:E)
    {D H h C:ℝ}(dp:0≤D)(hp:0≤H)(scale:(n:ℝ)*h^2=1)
    (budget:(∫y,m.Jsum y ∂μ)≤(C*(∫y,W y^3 ∂μ))*h^3)
    (pr:∀m:ℕ,n-4≤2*m→m≤n-4→RegularApprox 12 (D/(n:ℝ)^6) H ((step P)^[m] (indicatorTest A ma)))
    (gr:∀m:ℕ,n-4≤2*m→m≤n-4→RegularApprox 12 (D/(n:ℝ)^6) H ((step G)^[m] (indicatorTest A ma))):
    |(Measure.pi (fun _:Fin n=>P)).real {y|x+∑i,y i∈A}-
      ∑j ∈ range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] (indicatorTest A ma))).value x|
      ≤ (16*D+(H*C^4)*(∫y,W y^2 ∂μ)^3*(∫y,W y^6 ∂μ))/(n:ℝ)^2:=
  sixth_moment_smooth_event μ m me P G mp mg mt iJ W wp wi n nn A ma x dp hp scale budget
    (regular_mixed_of_pure_blocks P G _ pr gr)
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.sixth_moment_pure_blocks
