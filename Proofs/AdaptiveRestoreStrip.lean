import AdaptiveSlicing
import AdaptiveProduct
import AdaptiveWeights
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open CutProjection ScalarMarked
set_option maxHeartbeats 700000
theorem iid_strip {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f g:Ω→ℝ) (fm:Measurable f) (gm:Measurable g) (k l:ℕ)
    {a x scale C ε K G c E M:ℝ} (an:0≤a) (xn:0≤x) (sp:0<scale) (cn:0≤C) (en:0≤ε)
    (ax:a*x≤scale) (K0:0≤K) (fb:∀u,|a*f u|≤K) (G0:0≤G) (gb:∀u,|g u|≤G):
    let θ:=fun u=>a*f u
    let ν:=μ.withDensity (fun u=>ENNReal.ofReal (likelihood μ θ u))
    let Z:=∫u,exp (θ u) ∂μ
    let N:=fun d=>blockFactor k l (∫u,exp (θ u+d*g u) ∂μ) Z c
    (∀u d:ℝ,0≤d → (array ν l).real {z|u≤rowsum f z ∧ rowsum f z≤u+d}≤C*(d+ε)) →
    N (2*scale)≤M → N (-(2*scale))≤M → N (2*scale)+N (-(2*scale))-2*N 0≤E →
    ((array μ k).prod (array μ l)).real {z|strip x (rowsum g z.1) (rowsum f z.1+rowsum f z.2)}≤
       exp (((k+l:ℕ):ℝ)*c-a*x)*C*(2*x*(4*E/scale^2)+ε*(2*M)):=by
  intro θ ν Z N win plus minus delta
  have tm:Measurable θ:=measurable_const.mul fm
  letI : IsProbabilityMeasure ν:=(normalized_tilt μ θ tm K K0 fb).2.2.2.1
  letI : IsProbabilityMeasure (array ν k):=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array ν l):=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ k):=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ l):=Measure.pi.instIsProbabilityMeasure _
  have zi:Integrable (fun y=>exp (θ y)) μ:=(integrable_const (μ:=μ) (exp K)).mono' tm.exp.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (abs_le.mp (fb x)).2)
  have zp:0<Z:=integral_exp_pos zi
  let H:=Z^(k+l)/exp (((k+l:ℕ):ℝ)*c)
  have hp:0<H:=by dsimp [H];positivity
  let V:=rowsum (m:=k) g
  let W:=fun y=>exp (scale*|V y|)
  let μk:=array ν k
  have rm {i} (u:Ω→ℝ) (um:Measurable u):Measurable (rowsum (m:=i) u):=Finset.measurable_sum _ (fun j _=>um.comp (measurable_pi_apply j))
  have vm:Measurable V:=rm g gm
  have vmB (y:Fin k→Ω):|V y|≤k*G:=(Finset.abs_sum_le_sum_abs ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin k) _=>gb (y i)))
  have mg (d:ℝ):H*(∫y,exp (d*V y) ∂μk)=N d:=normalized_mark μ f g fm a K0 fb k l d c
  have zer:N 0=H:=by dsimp [N,H];simp only [zero_mul,add_zero];exact normalized_mass k l Z c
  rw [←mg,←mg,zer] at delta
  rw [←mg] at plus minus
  simp only [neg_mul] at delta minus
  obtain ⟨one,two⟩:=mark_integrals μk V vm hp sp (mul_nonneg (Nat.cast_nonneg k) G0) vmB plus minus delta
  change H*(∫y,W y ∂μk)≤2*M at one
  change H*scale^2*(∫y,(V y)^2*W y ∂μk)≤4*E at two
  have tn:H*(∫y,(V y)^2*W y ∂μk)≤4*E/scale^2:=by apply (le_div_iff₀ (sq_pos_of_pos sp)).mpr;convert two using 1;ring
  have wi:Integrable W μk:=(integrable_const (μ:=μk) (exp (scale*(k*G)))).mono' ((measurable_const.mul vm.abs).exp.aestronglyMeasurable)
    (ae_of_all _ fun y=>by change ‖exp _‖≤_;rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (vmB y) sp.le))
  have ji:Integrable (fun y=>(V y)^2*W y) μk:=(integrable_const (μ:=μk) ((k*G)^2*exp (scale*(k*G)))).mono'
    ((vm.pow_const 2).mul (measurable_const.mul vm.abs).exp).aestronglyMeasurable
    (ae_of_all _ fun y=>by
      change ‖V y^2*W y‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
      have q:=pow_le_pow_left₀ (abs_nonneg _) (vmB y) 2
      rw [sq_abs] at q
      exact mul_le_mul q (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (vmB y) sp.le)) (exp_pos _).le (sq_nonneg _))
  let F:=fun y=>W y*(C*(2*x*(V y)^2+ε))
  have fe (y):F y=(C*(2*x))*(V y^2*W y)+(C*ε)*W y:=by unfold F;ring
  have fi:Integrable F μk:=by rw [funext fe];exact (ji.const_mul _).add (wi.const_mul _)
  have fn(y):0≤F y:=by dsimp [F,W];positivity
  have val:(∫y,F y ∂μk)=C*(2*x)*(∫y,(V y)^2*W y ∂μk)+(C*ε)*(∫y,W y ∂μk):=by
    simp_rw [fe];rw [integral_add (ji.const_mul _) (wi.const_mul _),integral_const_mul,integral_const_mul]
  have eq:=conditional_strip (array ν k) (array ν l) (rowsum f) V (rowsum f) (rm f fm) vm (rm f fm) an xn cn en ax win
  dsimp only at eq
  have dn:=split_density μ fm a K0 fb k l x
  dsimp only at dn
  rw [dn,Measure.smul_apply] at eq
  change ENNReal.ofReal (exp (a*x)/Z^(k+l))*_≤∫⁻ y,ENNReal.ofReal (F y) ∂μk at eq
  rw [←ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ fn)] at eq
  have re:=ENNReal.toReal_mono (by finiteness) eq
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (pow_nonneg zp.le _)),ENNReal.toReal_ofReal (integral_nonneg fn)] at re
  let prob:=((array μ k).prod (array μ l)).real {z|strip x (rowsum g z.1) (rowsum f z.1+rowsum f z.2)}
  change exp (a*x)/Z^(k+l)*prob≤∫y,F y ∂μk at re
  have amp:H*(∫y,F y ∂μk)≤C*(2*x*(4*E/scale^2)+ε*(2*M)):=by
    rw [val]
    have s1:=mul_le_mul_of_nonneg_left tn (by positivity : 0≤C*(2*x))
    have s0:=mul_le_mul_of_nonneg_left one (by positivity : 0≤C*ε)
    nlinarith only [s1,s0]
  change prob≤_
  rw [exp_sub,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos zp _)] at re
  dsimp only [H] at amp
  rw [div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)] at amp
  nlinarith only [re,amp]
end SelfNormalized.AdaptiveMarks
end
