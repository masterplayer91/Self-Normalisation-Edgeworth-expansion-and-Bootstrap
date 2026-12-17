import KernelPrimitive
import SixthRateBridge
import PrimitiveMoments
open MeasureTheory Set Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open EmpiricalCalibration
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

/-- The remaining input here concerns a smooth approximation to the
leave-k-out translated event. No estimate for any signed difference is an
assumption. k=1,2,4 correspond to the three retained error orders. -/
theorem marked_event_smooth_bound (μ:Measure Ω) [IsProbabilityMeasure μ]
    (m:Marks Ω E) (me:MeasMarks m) (P G:Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (mp:μ.map (m.r true)=P) (mg:μ.map (m.r false)=G)
    (mt:MatchedPrimitives μ m) (iJ:∀a,Integrable (m.J a) μ)
    (n k:ℕ) (kn:k≤n) (A:Set E) (ma:MeasurableSet A) (x:E)
    {δ H:ℝ} (dp:0≤δ) (hp:0≤H)
    (cont:∀j,j+k≤n → ∃ S:Test E,
      (∀y,|(mixed P G (n-k) j (indicatorTest A ma)).value y-S.value y| ≤ δ) ∧
      ContDiff ℝ (3*k:ℕ) S.value ∧
      ∀l≤3*k,∀y,‖iteratedFDeriv ℝ l S.value y‖ ≤ H) :
    |(Measure.pi (fun _:Fin n=>P)).real {y|x+∑i,y i∈A}-
      ∑j ∈ range k,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] (indicatorTest A ma))).value x|
      ≤ (n.choose k:ℝ)*(2^k*δ+H*(∫y,m.Jsum y ∂μ)^k) := by
  have fp : 0≤∫y,m.Jsum y ∂μ := integral_nonneg m.Jsum_nonneg
  apply replacement_from_continuations P G A ma n k kn x _ _ dp (by positivity)
  intro j h
  obtain ⟨S,cl,sm,der⟩:=cont j h
  exact ⟨S,cl,primitive_defect_bound μ m me P G mp mg mt iJ k S hp sm der x⟩

/-- Sixth-moment, no-log remainder for the actual fourth row jet given
uniform order-twelve regularization of the translated event. The exposed
analytic hypothesis is independent of the target coverage and of its
Edgeworth coefficients. -/
theorem sixth_moment_smooth_event (μ:Measure Ω) [IsProbabilityMeasure μ]
    (m:Marks Ω E) (me:MeasMarks m) (P G:Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (mp:μ.map (m.r true)=P) (mg:μ.map (m.r false)=G)
    (mt:MatchedPrimitives μ m) (iJ:∀a,Integrable (m.J a) μ)
    (W:Ω→ℝ) (wp:∀x,0≤W x) (wi:∀j:ℕ,j≤6→Integrable (fun x=>W x^j) μ)
    (n:ℕ) (nn:4≤n) (A:Set E) (ma:MeasurableSet A) (x:E)
    {D H h C:ℝ} (d0:0≤D)(H0:0≤H)(scale:(n:ℝ)*h^2=1)
    (budget:(∫ y,m.Jsum y ∂μ)≤(C*(∫ y,W y^3 ∂μ))*h^3)
    (cont:∀j,j+4≤n→∃ S:Test E,
      (∀y,|(mixed P G (n-4) j (indicatorTest A ma)).value y-S.value y| ≤ D/(n:ℝ)^6) ∧
      ContDiff ℝ 12 S.value ∧ ∀l≤12,∀y,‖iteratedFDeriv ℝ l S.value y‖ ≤ H):
    |(Measure.pi (fun _:Fin n=>P)).real {y|x+∑i,y i∈A}-
      ∑j ∈ range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] (indicatorTest A ma))).value x|
      ≤ (16*D+(H*C^4)*(∫y,W y^2 ∂μ)^3*(∫y,W y^6 ∂μ))/(n:ℝ)^2 := by
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have sc:h^12*(n:ℝ)^6=1:=calc
    _=((n:ℝ)*h^2)^6:=by ring
    _=1:=by rw [scale];norm_num
  apply fourth_jet_endpoint P G μ W wp wi n nn A ma x d0 (mul_nonneg H0 (by positivity))
  intro j jn
  obtain ⟨S,cl,sm,bnd⟩:=cont j jn
  refine ⟨S,cl,(four_defect_smooth μ m me P G mp mg mt iJ S H0 sm bnd budget x).trans_eq ?_⟩
  apply (eq_div_iff (pow_ne_zero _ np.ne')).mpr
  calc _ = (H*C^4*(∫y,W y^3 ∂μ)^4)*(h^12*(n:ℝ)^6) := by ring
       _ = _ := by rw [sc,mul_one]
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.marked_event_smooth_bound
#print axioms SelfNormalized.BootstrapInterpolation.sixth_moment_smooth_event
