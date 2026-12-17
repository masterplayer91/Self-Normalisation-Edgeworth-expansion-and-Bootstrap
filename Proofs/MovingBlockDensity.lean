import EmpiricalDensityLaw
import UniformImage
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped FourierTransform RealInnerProductSpace ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open ShapeInverse
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]

theorem real_jet_bound {r j:ℕ}{f:V→ℂ}(fd:ContDiff ℝ r f)(jr:j≤r)(z:V):
    ‖iteratedFDeriv ℝ j (fun x=>(f x).re) z‖≤‖iteratedFDeriv ℝ j f z‖:=by
  let q:=Complex.reCLM
  have le:‖q‖≤1:=q.opNorm_le_bound zero_le_one (fun z=>by simpa [q,Real.norm_eq_abs] using Complex.abs_re_le_norm z)
  have a:=q.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ j f z)
  rw [←q.iteratedFDeriv_comp_left fd.contDiffAt (by exact_mod_cast jr)] at a
  exact a.trans (by simpa using mul_le_mul_of_nonneg_right le (norm_nonneg _))

theorem two_powers {A C:ℝ} (K:ℕ)(x:V)(M:ℝ)(mp:0≤M)(small:M≤A)(large:‖x‖^K*M≤C):
    M≤((2:ℝ)^K*max A C)*decay K x:=by
  have w:(1+‖x‖)^K*M≤(2:ℝ)^K*max A C:=by
    rcases le_total ‖x‖ 1 with lo|lo
    · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤1+‖x‖) (by linarith : 1+‖x‖≤2) K) mp).trans
      exact mul_le_mul_of_nonneg_left (small.trans (le_max_left _ _)) (by positivity)
    · have t:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity:0≤1+‖x‖) (by linarith:1+‖x‖≤2*‖x‖) K) mp
      rw [mul_pow,mul_assoc] at t
      exact t.trans (mul_le_mul_of_nonneg_left (large.trans (le_max_right _ _)) (by positivity))
  rw [decay,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm];exact w

theorem RealDensitySet {V:Type*}[MeasurableSpace V](ν μ:Measure V)(f:V→ℝ)(pos:∀z,0≤f z)
    (integ:Integrable f μ)(H:ν=μ.withDensity (fun z=>ENNReal.ofReal (f z)))(A:Set V)(ma:MeasurableSet A):
    ν.real A=∫z in A,f z ∂μ:=by
  rw [Measure.real,H,withDensity_apply _ ma,←ofReal_integral_eq_lintegral_ofReal integ.integrableOn (ae_of_all _ pos),
    ENNReal.toReal_ofReal (integral_nonneg pos)]

/-- Concrete normalized density with uniform weighted jets for a block sum under Gaussian smoothing.
The density describes the measure of every Borel set, in the Fourier coordinates scaled by (2π)⁻¹. -/
theorem labelled_real_density {p:ℕ}[NeZero p](r G:ℕ)(g:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B):
    ∃C:ℝ, 0 ≤ C ∧ ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^5→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^5→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^4)
      let L:=(sumGroups ν).map (fun x=>(2*Real.pi)⁻¹ • x)
      ∃d:EV p→ℝ,ContDiff ℝ r d ∧ (∀z,0≤d z) ∧ Integrable d ∧ (∫z,d z)=1 ∧
       (∀A:Set (EV p),MeasurableSet A→L.real A=∫z in A,d z) ∧
       (∀z (j:ℕ),j≤r→‖iteratedFDeriv ℝ j d z‖≤C*decay (p+1) z):=by
  choose U up pos0 using fun (j:ℕ)=>labelled_pointwise (p:=p) j 0 G (by omega) bp rp rr ap zp B0
  choose V vp posK using fun (j:ℕ)=>labelled_pointwise (p:=p) j (p+1) G g bp rp rr ap zp B0
  let W:=fun j=>(2:ℝ)^(p+1)*max (U j) (V j)
  have wp(j):0≤W j:=mul_nonneg (by positivity) ((up j).trans (le_max_left _ _))
  obtain ⟨_,reg⟩:=labelled_L1 (p:=p) r G g bp rp rr ap zp B0
  obtain ⟨_,zer⟩:=labelled_L1 (p:=p) 0 G g bp rp rr ap zp B0
  refine ⟨∑j∈range (r+1),W j,sum_nonneg (fun i _=>wp i),?_⟩
  intro n m μ inst h hp hs mlo mhi Db supp cent gap ν L
  let σ:=τ/(n:ℝ)^4
  have np:0<n:=by
    by_contra! hn
    have z:n=0:=by omega
    subst n;norm_num at hs
  have sp:0<σ:=by dsimp [σ];positivity
  let laws:=fun i:Fin G=>groupLaw μ (m i) h
  letI(i:Fin G):IsProbabilityMeasure (laws i):=groupProbability μ (m i) h
  letI(i:Fin G):IsProbabilityMeasure (ν i):=isProbabilityMeasure_map (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+σ • z.2)).aemeasurable
  letI:IsProbabilityMeasure L:=isProbabilityMeasure_map (by fun_prop:Measurable (fun x:EV p=>(2*Real.pi)⁻¹ • x)).aemeasurable
  let f:=𝓕 (fun t:EV p=>∏i,charFun (ν i) t)
  let d:=fun x:EV p=>(f x).re
  have fd:ContDiff ℝ r f:=(reg n m μ hp hs mlo mhi Db supp cent gap).1
  have dd:ContDiff ℝ r d:=Complex.reCLM.contDiff.comp fd
  have ig:Integrable (fun z=>‖f z‖):=by simpa only [norm_iteratedFDeriv_zero] using (zer n m μ hp hs mlo mhi Db supp cent gap).2.1
  have idd:Integrable d:=ig.mono' dd.continuous.aestronglyMeasurable (ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact Complex.abs_re_le_norm _)
  have dp(x):0≤d x:=by
    have a:=labelled_heat laws sp (by omega) x
    change f x=_ at a
    dsimp only [d];rw [a,←Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (rpow_nonneg (by positivity) _) (integral_nonneg (fun y=>(exp_pos _).le))
  have eqn:=density_noised_sum laws sp (by omega) ig
  have prob(A:Set (EV p))(am:MeasurableSet A):L.real A=∫z in A,d z:=RealDensitySet _ _ _ dp idd eqn A am
  refine ⟨d,dd,dp,idd,?_,prob,?_⟩
  · simpa using (prob univ .univ).symm
  · intro z j jr
    have u:=pos0 j n m μ hp hs mlo mhi Db supp cent gap z
    simp only [pow_zero,one_mul] at u
    have v:=posK j n m μ hp hs mlo mhi Db supp cent gap z
    have jet:‖iteratedFDeriv ℝ j d z‖≤W j*decay (p+1) z:=(real_jet_bound fd jr z).trans (two_powers (p+1) z _ (norm_nonneg _) u v)
    exact jet.trans (mul_le_mul_of_nonneg_right (single_le_sum (s:=range (r+1)) (fun i _=>wp i) (mem_range.mpr (by omega))) (decay_pos _ _).le)
end SelfNormalized.EmpiricalOrdinary
