import TrueReservoirCount
import EndpointTruncation
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open TrueBoundedComponent EmpiricalFrequency EmpiricalTwoBands EmpiricalEndpoint
variable {Ω J:Type*}[MeasurableSpace Ω][Fintype J]
def ravg {n:ℕ}(f:Ω→ℝ)(z:Fin n→Ω):ℝ:=(n:ℝ)⁻¹*∑i,f (z i)
def meansCost (n m:ℕ)(δ U:ℝ):ℝ:=m*(4*exp (-(n:ℝ)*(δ/U)^2/64))

theorem mean_tail (μ:Measure Ω)[IsProbabilityMeasure μ](f:Ω→ℝ)(fm:Measurable f){U δ:ℝ}(up:0<U)
    (bd:∀x,|f x|≤U)(dp:0≤δ)(du:δ≤U)(n:ℕ)(np:0<n):
    (Measure.pi (fun _:Fin n=>μ)).real {x:Fin n→Ω| δ≤|ravg f x-∫y,f y ∂μ|}≤4*exp (-(n:ℝ)*(δ/U)^2/64):=by
  let g:=fun x:Ω=>(((f x/U):ℝ):ℂ)
  have gm:Measurable g:=Complex.continuous_ofReal.measurable.comp (fm.div_const _)
  have gb(x):‖g x‖≤1:=by dsimp only [g];rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos up,div_le_one up];exact bd x
  have h:=empirical_phase_concentration μ n np g gm gb (δ/U) (div_nonneg dp up.le) ((div_le_one up).mpr du)
  apply (measureReal_mono _).trans h
  intro z hz
  have av:EmpiricalFrequency.average g z=((ravg f z/U:ℝ):ℂ):=by
    simp only [EmpiricalFrequency.average,ravg,g,←sum_div];push_cast;simp only [←sum_div];ring
  have im:(∫y,g y ∂μ)=(((∫y,f y ∂μ)/U:ℝ):ℂ):=by
    simp only [g,integral_complex_ofReal,integral_div]
  change δ/U≤‖EmpiricalFrequency.average g z-∫y,g y ∂μ‖
  rw [av,im,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←sub_div,abs_div,abs_of_pos up]
  exact div_le_div_of_nonneg_right hz up.le

def finiteErr {n:ℕ}(f:J→Ω→ℝ)(μ:Measure Ω)(δ:ℝ):Set (Fin n→Ω):=
  {z|∃j: J,δ≤|ravg (f j) z-∫y,f j y ∂μ|}

theorem finite_mean_tail (μ:Measure Ω)[IsProbabilityMeasure μ](f:J→Ω→ℝ)(fm:∀j,Measurable (f j))
    {U δ:ℝ}(up:0<U)(bd:∀j x,|f j x|≤U)(dp:0≤δ)(du:δ≤U)(n:ℕ)(np:0<n):
    (Measure.pi (fun _:Fin n=>μ)).real (finiteErr f μ δ)≤meansCost n (Fintype.card J) δ U:=by
  rw [show finiteErr (n:=n) f μ δ=⋃j:J,{z|δ≤|ravg (f j) z-∫y,f j y ∂μ|} by ext;simp [finiteErr]]
  apply (measureReal_iUnion_fintype_le _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,meansCost] using sum_le_sum (s:=univ) (fun j _=>mean_tail μ (f j) (fm j) up (bd j) dp du n np)

/-- Common-index outer resampling, simultaneously for a finite family of
bounded functions. Retains absolute deviations from the original expectation
at the next level as well. -/
theorem two_means (μ:Measure Ω)[IsProbabilityMeasure μ](f:J→Ω→ℝ)(fm:∀j,Measurable (f j))
    {U δ:ℝ}(up:0<U)(bd:∀j x,|f j x|≤U)(dp:0<δ)(du:δ≤U)(n:ℕ)[NeZero n]:
    ∃E:Set (Fin n→Ω),(Measure.pi (fun _:Fin n=>μ)).real E≤meansCost n (Fintype.card J) δ U ∧
      ∀x:Fin n→Ω,x∉E →
      (∀j,|ravg (f j) x-∫y,f j y ∂μ|≤δ) ∧
      ∃E':Set (Fin n→Fin n),(Measure.pi (fun _:Fin n=>indexLaw n)).real E'≤meansCost n (Fintype.card J) δ U ∧
      ∀σ:Fin n→Fin n,σ∉E'→∀j,|ravg (f j) (fun i=>x (σ i))-∫y,f j y ∂μ|≤2*δ:=by
  let np:=NeZero.pos n
  refine ⟨finiteErr f μ δ,finite_mean_tail μ f fm up bd dp.le du n np,?_⟩
  intro x hx
  have orig(j:J):|ravg (f j) x-∫y,f j y ∂μ|≤δ:=le_of_lt (lt_of_not_ge (fun h=>hx ⟨j,h⟩))
  let g:=fun (j:J)(i:Fin n)=>f j (x i)
  refine ⟨orig,finiteErr g (indexLaw n) δ,finite_mean_tail (indexLaw n) g (fun _=>measurable_of_finite _) up (fun j i=>bd j (x i)) dp.le du n np,?_⟩
  intro σ hσ j
  have sec:|ravg (g j) σ-∫y,g j y ∂indexLaw n|≤δ:=le_of_lt (lt_of_not_ge (fun h=>hσ ⟨j,h⟩))
  rw [index_real] at sec
  change |ravg (f j) (fun i=>x (σ i))-ravg (f j) x|≤δ at sec
  exact (abs_sub_le _ (ravg (f j) x) _).trans (by linarith [orig j])

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.two_means
