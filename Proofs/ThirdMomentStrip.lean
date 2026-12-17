import FejerConcentration
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
variable {Ω:Type*}[MeasurableSpace Ω]

theorem iid_wave (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→ℝ)(m:ℕ)(h t:ℝ) :
    wave (Measure.pi fun _:Fin m=>μ) (fun z=>h*∑i,X (z i)) t=(wave μ X (h*t))^m := by
  have eq (z:Fin m→Ω):t*(h*∑i,X (z i))=∑i,(h*t)*X (z i):=by rw [←Finset.mul_sum];ring
  unfold wave
  simp_rw [eq]
  simpa [Cramer.phi] using Cramer.independent_phases (fun _:Fin m=>μ) (fun _ y=>(h*t)*X y)

/-- Distribution-free interval concentration for the opposite half of a
linearized fitted face. The variance is that of one row. The number of
summands may be smaller than the total sample defining h. -/
theorem actual_iid_strip (μ:Measure Ω) [IsProbabilityMeasure μ] (X:Ω→ℝ)(mx:Measurable X)
    (x1:Integrable X μ)(x2:Integrable (fun x=>X x^2) μ)(x3:Integrable (fun x=>|X x|^3) μ)
    (mean:(∫x,X x ∂μ)=0) {v:ℝ}(vp:0<v)(var:(∫x,X x^2 ∂μ)=v)
    (m:ℕ) {h α:ℝ} (hp:0<h)(ap:0<α)(portion:α≤(m:ℝ)*h^2)
    (x w:ℝ)(wp:0≤w):
    (Measure.pi fun _:Fin m=>μ).real {z | abs (h*(∑i,X (z i))-x)≤w} ≤
      2*Real.sqrt (Real.pi/(α*v/4))*
        (2*w+h*Real.sqrt v+16*h*(∫z,|X z|^3 ∂μ)/v) := by
  let M:=∫z,|X z|^3 ∂μ
  have mp:0≤M:=integral_nonneg (fun y=>pow_nonneg (abs_nonneg _) _)
  let D:=2*w+h*Real.sqrt v+16*h*M/v
  have dp:0<D:=by dsimp only [D];positivity
  let T:=D⁻¹
  have tp:0<T:=inv_pos.mpr dp
  have rest:0≤16*h*M/v:=by positivity
  have wD:2*w≤D:=by dsimp only [D];linarith only [rest,mul_nonneg hp.le (Real.sqrt_nonneg v)]
  have rD:h*Real.sqrt v≤D:=by dsimp [D];linarith [div_nonneg (show 0≤16*h*M by positivity) vp.le]
  have mD:16*h*M/v≤D:=by dsimp [D];linarith [mul_nonneg hp.le (Real.sqrt_nonneg v)]
  have tw:T*w≤1/2:=by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    calc T*w*2=T*(2*w):=by ring
         _≤T*D:=mul_le_mul_of_nonneg_left wD tp.le
         _=1:=inv_mul_cancel₀ dp.ne'
  let prodLaw:=Measure.pi (fun _:Fin m=>μ)
  let Y:=fun z:Fin m→Ω=>h*∑i,X (z i)
  have my:Measurable Y:=by dsimp [Y];fun_prop
  have band(t:ℝ)(tt:|t|≤T):‖wave prodLaw Y t‖≤Real.exp (-(α*v/4)*t^2):=by
    have tD:|t| *D≤1:=by
      exact (mul_le_mul_of_nonneg_right tt dp.le).trans_eq (inv_mul_cancel₀ dp.ne')
    have varsmall:|h*t| *Real.sqrt v≤1:=by
      rw [abs_mul,abs_of_pos hp]
      nlinarith only [mul_le_mul_of_nonneg_left rD (abs_nonneg t),tD]
    have sqsmall:(h*t)^2*v≤2:=by
      have he : (|h*t| *Real.sqrt v)^2≤1 := by simpa using pow_le_pow_left₀ (by positivity) varsmall 2
      rw [mul_pow,sq_abs,Real.sq_sqrt vp.le] at he;linarith
    have ts:16*|h*t| *M≤v:=by
      rw [abs_mul,abs_of_pos hp]
      have e:=((mul_le_mul_of_nonneg_left mD (abs_nonneg t)).trans tD)
      rw [←mul_div_assoc] at e
      exact (by nlinarith only [(div_le_iff₀ vp).mp e])
    have raw:=moment_damping μ X mx x1 x2 x3 mean var sqsmall ts
    have ee :=pow_le_pow_left₀ (norm_nonneg _) raw m
    rw [←Real.exp_nat_mul] at ee
    change ‖wave (Measure.pi fun _:Fin m=>μ) (fun z=>h*∑i,X (z i)) t‖≤_
    rw [iid_wave,norm_pow]
    apply ee.trans (Real.exp_le_exp.mpr _)
    nlinarith only [mul_le_mul_of_nonneg_right portion (mul_nonneg vp.le (sq_nonneg t))]
  have b:=fejer_strip prodLaw Y my x (by positivity:0<α*v/4) tp tw band
  simpa only [T,div_inv_eq_mul,D,M,prodLaw,Y] using b
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.actual_iid_strip
