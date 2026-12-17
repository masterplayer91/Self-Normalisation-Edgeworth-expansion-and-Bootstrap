import KernelPrimitive
import ThirdMomentStrip
open MeasureTheory Finset Function
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
open BootstrapInterpolation EmpiricalCalibration
variable {E Ω:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

/-- A common bounded Borel test (including the same auxiliary smoothing noise
at both endpoints) may be used for all replacements. A per-step exceptional
probability pays only twice its size. -/
theorem common_test_lindeberg (μ:Measure Ω) [IsProbabilityMeasure μ]
    (m:Marks Ω E)(me:MeasMarks m)(P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (p:μ.map (m.r true)=P)(g:μ.map (m.r false)=G)(mt:MatchedPrimitives μ m)
    (ij:∀a,Integrable (m.J a) μ)(n:ℕ)(hn:1≤n)(f:Test E)(x:E)
    {e H:ℝ}(ep:0≤e)(hp:0≤H)
    (hyb:∀j,j+1≤n→∃S:Test E,
      (∀y,|(mixed P G (n-1) j f).value y-S.value y|≤e) ∧
      ContDiff ℝ 3 S.value ∧ ∀l≤3,∀y,‖iteratedFDeriv ℝ l S.value y‖≤H):
    |(∫z:Fin n→E,f.value (x+∑i,z i) ∂Measure.pi (fun _=>P))-
      (∫z:Fin n→E,f.value (x+∑i,z i) ∂Measure.pi (fun _=>G))| ≤
      n*(2*e+H*(∫y,m.Jsum y ∂μ)) := by
  have ip:0≤∫y,m.Jsum y ∂μ:=integral_nonneg m.Jsum_nonneg
  have b:=row_replacement_bound P G n 1 hn f x (ε:=2*e+H*(∫y,m.Jsum y ∂μ))
    (by positivity) (fun j jn=>by
      obtain ⟨S,near,sm,bnd⟩:=hyb j jn
      have a:=primitive_defect_bound μ m me P G p g mt ij 1 S hp sm (by simpa using bnd) x
      have c:=iterated_defect_close P G _ S near 1 x
      rw [mixed_commutes_defect]
      simp only [pow_one] at c a
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp c).1,(abs_le.mp a).1],
        by linarith only [(abs_le.mp c).2,(abs_le.mp a).2]⟩)
  simpa [iid_integral,Finset.sum_range_succ] using b

/-- Ordinarily resampled or population linear rows place only their numerator
in the row increment. Consequently the replacement cost is exactly the sum
of their third absolute moments in the chosen vector norm. -/
def linearMarks (X Z:Ω→E)(h:ℝ):Marks Ω E where
  u:=fun b y=>if b then h • X y else h • Z y
  s:=fun _ _=>0
  k:=fun _ _=>0

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] in
theorem linear_cost (X Z:Ω→E)(h:ℝ)(y:Ω):
    (linearMarks X Z h).Jsum y=|h|^3*(‖X y‖^3+‖Z y‖^3):=by
  classical
  simp [Marks.Jsum,Marks.J,linearMarks,primitiveCost,norm_smul,Real.norm_eq_abs,mul_pow,mul_add]

theorem linear_sum_cost (μ:Measure Ω)(X Z:Ω→E)(h:ℝ)
    (x3:Integrable (fun y=>‖X y‖^3) μ)(z3:Integrable (fun y=>‖Z y‖^3) μ):
    (∫y,(linearMarks X Z h).Jsum y ∂μ)=|h|^3*((∫y,‖X y‖^3 ∂μ)+(∫y,‖Z y‖^3 ∂μ)):=by
  simp_rw [linear_cost]
  rw [integral_const_mul,integral_add x3 z3]

/-- The observed-law and reference-law smooth expectations, evaluated on the
actual independent row arrays, at h=1/√n. -/
theorem linear_lindeberg_rate (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Z:Ω→E)(mx:Measurable X)(mz:Measurable Z)(h:ℝ)(h0:0<h)
    (n:ℕ)(hn:1≤n)(scale:(n:ℝ)*h^2=1)(P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (p:μ.map (fun y=>h • X y)=P)(g:μ.map (fun y=>h • Z y)=G)
    (mt:MatchedPrimitives μ (linearMarks X Z h))
    (x3:Integrable (fun y=>‖X y‖^3) μ)(z3:Integrable (fun y=>‖Z y‖^3) μ)
    (f:Test E)(x:E){B H:ℝ}(bp:0≤B)(hp:0≤H)
    (hyb:∀j,j+1≤n→∃S:Test E,
      (∀y,|(mixed P G (n-1) j f).value y-S.value y|≤B*h^3) ∧
      ContDiff ℝ 3 S.value ∧ ∀l≤3,∀y,‖iteratedFDeriv ℝ l S.value y‖≤H):
    |(∫z:Fin n→E,f.value (x+∑i,z i) ∂Measure.pi (fun _=>P))-
     (∫z:Fin n→E,f.value (x+∑i,z i) ∂Measure.pi (fun _=>G))| ≤
     (2*B+H*((∫y,‖X y‖^3 ∂μ)+(∫y,‖Z y‖^3 ∂μ)))*h := by
  let m:=linearMarks X Z h
  have mm:MeasMarks m:=by
    constructor
    · intro b;cases b
      · exact mz.const_smul h
      · exact mx.const_smul h
    · intro _;exact measurable_const
    · intro _;exact measurable_const
  have jtrue:(m.J true)=(fun y=>|h|^3*‖X y‖^3):=by funext y;simp [m,Marks.J,linearMarks,primitiveCost,norm_smul,Real.norm_eq_abs,mul_pow]
  have jfalse:(m.J false)=(fun y=>|h|^3*‖Z y‖^3):=by funext y;simp [m,Marks.J,linearMarks,primitiveCost,norm_smul,Real.norm_eq_abs,mul_pow]
  have ij:∀b,Integrable (m.J b) μ:=by
    intro b;cases b
    · rw [jfalse];exact z3.const_mul _
    · rw [jtrue];exact x3.const_mul _
  have pp:μ.map (m.r true)=P:=by
    rw [show m.r true=(fun y=>h • X y) from funext fun y=>by simp [Marks.r,linearMarks,m]];exact p
  have gg:μ.map (m.r false)=G:=by
    rw [show m.r false=(fun y=>h • Z y) from funext fun y=>by simp [Marks.r,linearMarks,m]];exact g
  have a:=common_test_lindeberg μ m mm P G pp gg mt ij n hn f x (by positivity:0≤B*h^3) hp hyb
  rw [show (∫y,m.Jsum y ∂μ)=_ from linear_sum_cost μ X Z h x3 z3,abs_of_pos h0] at a
  apply a.trans_eq
  linear_combination (2*B+H*((∫y,‖X y‖^3 ∂μ)+(∫y,‖Z y‖^3 ∂μ)))*h*scale
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.linear_lindeberg_rate
