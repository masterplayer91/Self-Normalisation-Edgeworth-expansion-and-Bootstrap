import EmpiricalDensityLaw
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped NNReal FourierTransform RealInnerProductSpace Topology
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary
/-- Positivity of the inverse of an integrable characteristic function, directly
from normalized Gaussian mollification, even for a discrete generating law. -/
theorem positive_inverse {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ](ic:Integrable (charFun μ))(x:EV p):
    0≤(𝓕 (charFun μ) x).re ∧ 𝓕 (charFun μ) x=((𝓕 (charFun μ) x).re:ℂ):=by
  let b:=fun n:ℕ=>1/((n:ℝ)+1)
  have bp(n:ℕ):0<b n:=by dsimp [b];positivity
  let h:=fun (n:ℕ)(u:EV p)=>exp (-(b n)*‖u‖^2)
  let Q:=fun n:ℕ=>𝓕 (fun u:EV p=>(h n u:ℂ)*charFun μ u) x
  let k:=fun u:EV p=>Complex.exp ((↑(-2*Real.pi*⟪u,x⟫)*Complex.I))
  have km:Continuous k:=by unfold k;fun_prop
  have kn(u):‖k u‖=1:=by simp [k,Complex.norm_exp]
  have j(n):Q n=∫u:EV p,k u*((h n u:ℂ)*charFun μ u):=by exact Real.fourierIntegral_eq' _ _
  have kf:𝓕 (charFun μ) x=∫u:EV p,k u*(charFun μ u):=Real.fourierIntegral_eq' _ _
  have hlim:Tendsto Q atTop (𝓝 (𝓕 (charFun μ) x)):=by
    simp_rw [show Q=fun n:ℕ=>∫u:EV p,k u*((h n u:ℂ)*charFun μ u) from funext j,kf]
    apply tendsto_integral_of_dominated_convergence (fun u:EV p=>‖charFun μ u‖)
    · intro n
      exact km.aestronglyMeasurable.mul (((by dsimp [h];fun_prop : Continuous (fun u:EV p=>(h n u:ℂ))).aestronglyMeasurable).mul ic.aestronglyMeasurable)
    · exact ic.norm
    · intro n;filter_upwards with u;rw [norm_mul,kn,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      apply mul_le_of_le_one_left (norm_nonneg _);apply exp_le_one_iff.mpr
      nlinarith only [mul_nonneg (bp n).le (sq_nonneg ‖u‖)]
    · filter_upwards with u
      have hs:Tendsto b atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
      have he:Tendsto (fun n=>h n u) atTop (𝓝 1):=by
        simpa [h] using (Real.continuous_exp.tendsto _).comp (hs.neg.mul_const (‖u‖^2))
      simpa using (tendsto_const_nhds (x:=k u)).mul ((Complex.continuous_ofReal.tendsto _ |>.comp he).mul_const (charFun μ u))
  have cl:IsClosed {v:ℂ|0≤v.re ∧ v.im=0}:=(isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
  have hz:𝓕 (charFun μ) x∈{v:ℂ|0≤v.re ∧ v.im=0}:=cl.mem_of_tendsto hlim (Eventually.of_forall (fun n=>by
    have a:=heat_fourier_identity μ (bp n) x;change Q n=_ at a;rw [a]
    simp only [←Complex.ofReal_mul,Set.mem_setOf_eq,Complex.ofReal_re,Complex.ofReal_im,and_true]
    exact mul_nonneg (rpow_nonneg (by positivity) _) (integral_nonneg (fun y=>(exp_pos _).le))))
  exact ⟨hz.1,Complex.ext rfl (by simpa only [Complex.ofReal_im] using hz.2)⟩
end SelfNormalized.OrdinaryCLT
