import LinearOrthantComparison
open MeasureTheory Set Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification

/-- Transfer of the actual opposite-fold strip to the scaled-row product
measure used by the replacement argument. -/
theorem marginal_strip {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    {p:ℕ}(X:Ω→Vec p)(mx:Measurable X)(P:Measure (Vec p))[IsProbabilityMeasure P]
    (h:ℝ)(hp:0<h)(mp:μ.map (fun z=>h • X z)=P)
    (m:ℕ){α v:ℝ}(ap:0<α)(portion:α≤(m:ℝ)*h^2)(j:Fin p)
    (i1:Integrable (fun z=>X z j) μ)(i2:Integrable (fun z=>X z j^2) μ)
    (i3:Integrable (fun z=>|X z j|^3) μ)(mean:(∫z,X z j ∂μ)=0)
    (vp:0<v)(var:(∫z,X z j^2 ∂μ)=v)(t w:ℝ)(wp:0≤w):
    (sums P m).real {z:Vec p|abs (z j-t)≤w}≤
      2*Real.sqrt (Real.pi/(α*v/4))*(2*w+h*Real.sqrt v+16*h*(∫z,|X z j|^3 ∂μ)/v) := by
  let f (z:Ω):Vec p:=h • X z
  have mf:Measurable f:=mx.const_smul h
  have pr:MeasurePreserving f μ P:=⟨mf,mp⟩
  have rows:=measurePreserving_pi (fun _:Fin m=>μ) (fun _=>P) (fun _=>pr)
  let A:Set (Vec p):={z|abs (z j-t)≤w}
  have ma:MeasurableSet A:=by apply measurableSet_le (g:=fun _=>w) <;> fun_prop
  have sm:Measurable (fun z:Fin m→Vec p=>∑i,z i):=by fun_prop
  have pull:=rows.measureReal_preimage ((sm ma).nullMeasurableSet)
  have ss:=actual_iid_strip μ (fun z=>X z j) ((measurable_pi_apply j).comp mx) i1 i2 i3 mean vp var m hp ap portion t w wp
  change (sums P m).real A≤_
  rw [sums,map_measureReal_apply sm ma,←pull]
  have eq: (fun z:Fin m→Ω=>fun i=>f (z i)) ⁻¹' ((fun z:Fin m→Vec p=>∑i,z i) ⁻¹' A)=
      {z:Fin m→Ω|abs (h*(∑i,X (z i) j)-t)≤w}:=by
    ext z;change |(∑i,f (z i)) j-t|≤w ↔ _
    simp only [Finset.sum_apply,f,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mem_setOf_eq]
  rw [eq];exact ss

theorem uniform_marginal_strip {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    {p:ℕ}(X:Ω→Vec p)(mx:Measurable X)(P:Measure (Vec p))[IsProbabilityMeasure P]
    (h:ℝ)(hp:0<h)(mp:μ.map (fun z=>h • X z)=P)
    (n:ℕ)(scale:(n:ℝ)*h^2=1)(j:Fin p)
    (i1:Integrable (fun z=>X z j) μ)(i2:Integrable (fun z=>X z j^2) μ)
    (i3:Integrable (fun z=>|X z j|^3) μ)(mean:(∫z,X z j ∂μ)=0)
    {κ K M:ℝ}(kp:0<κ)(low:κ≤∫z,X z j^2 ∂μ)(up:(∫z,X z j^2 ∂μ)≤K)
    (third:(∫z,|X z j|^3 ∂μ)≤M)(t w:ℝ)(wp:0≤w):
    let d:=2*Real.sqrt (Real.pi/(κ/4))
    (sums P n).real {z:Vec p|abs (z j-t)≤w}≤(2*d)*w+(d*(Real.sqrt K+16*M/κ))*h := by
  intro d
  let v:=∫z,X z j^2 ∂μ
  have vp:0<v:=kp.trans_le low
  let m3:=∫z,|X z j|^3 ∂μ
  have ok:0≤m3:=integral_nonneg (fun _=>pow_nonneg (abs_nonneg _) _)
  have dt:2*sqrt (Real.pi/(1*v/4))≤d:=by
    dsimp only [d];rw [one_mul]
    gcongr
  have dr : 16*h*m3/v≤16*h*M/κ:=by
    have mnon:0≤M:=ok.trans third
    apply div_le_div₀ (show 0≤16*h*M by positivity) (by gcongr) kp low
  have b:=marginal_strip μ X mx P h hp mp n (α:=1) zero_lt_one scale.ge j i1 i2 i3 mean vp rfl t w wp
  apply b.trans
  have ds:0≤d:=by dsimp only [d];positivity
  calc _ ≤ d*(2*w+h*sqrt K+16*h*M/κ) :=by
             apply mul_le_mul dt _ (by positivity) ds
             exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt up) hp.le) _) dr
       _ = _ :=by ring
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.uniform_marginal_strip
