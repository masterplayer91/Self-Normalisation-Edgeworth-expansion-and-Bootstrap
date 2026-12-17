import CubicRowInputs
import NormalizeBoundedParent
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalFrequency ShiftedInversion Cramer EmpiricalRankEvents
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}

theorem coordinate_units_bounds (x d:V p){l u:ℝ}(lp:0≤l)(dp:∀j,l≤d j ∧ d j≤u)(up:0≤u):
    l*‖x‖≤‖units d x‖ ∧ ‖units d x‖≤u*‖x‖:=by
  have mag i:‖units d x i‖=d i*‖x i‖:=by change |d i*x i|=d i*|x i|;rw [abs_mul,abs_of_nonneg (lp.trans (dp i).1)]
  have dif:‖l • x‖≤‖units d x‖:=by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro i
    simpa only [Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_eq_abs l,abs_of_nonneg lp] using
      (mul_le_mul_of_nonneg_right (dp i).1 (norm_nonneg (x i))).trans ((mag i) ▸ norm_le_pi_norm (units d x) i)
  constructor
  · simpa only [norm_smul,Real.norm_eq_abs l,abs_of_nonneg lp] using dif
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg up (norm_nonneg _))).2;intro i
    rw [mag];exact mul_le_mul (dp i).2 (norm_le_pi_norm _ _) (norm_nonneg _) up

/-- Standardization for the physical, transformed, possibly discrete row.
Its variance factors are computed from the actual law. The raw fixed shell
already controls the entire spectrum, including all off-diagonal entries. -/
theorem native_shell_standardize [NeZero p](μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→V p)
    (ym:Measurable Y)(s:∀j,MemLp (fun x=>Y x j) 2 μ){b ρ M B:ℝ}(bp:0<b)(r1:ρ<1)
    (Mp:0<M)(Bb:0≤B)(sb:∀x,‖Y x‖≤B)(cen:∀j,∫x,Y x j ∂μ=0)
    (variance:∀j,(∫x,(Y x j)^2 ∂μ)≤M)(shell:∀u:V p,‖u‖=b→‖phi μ (linLoad Y u)‖≤ρ):
    let κ:=2*(1-ρ)/(b^2*(p:ℝ));let K:=(p:ℝ)*M
    let l:=(sqrt K)⁻¹;let u:=(sqrt κ)⁻¹
    let d:=fun j=>(sqrt (physicalGram μ Y j j))⁻¹
    let Z:=fun x=>units d (Y x)
    (∀j,l≤d j ∧ d j≤u) ∧ Measurable Z ∧ (∀x,‖Z x‖≤u*‖Y x‖) ∧ (∀j,∫x,Z x j ∂μ=0) ∧
    ∃A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=physicalGram μ Z ∧
      (∀j,(A*A.transpose) j j=1) ∧
      (∀v:V p,(κ*l^2)*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
        GaussianOrthant.bil (A*A.transpose) v v≤(K*u^2)*rowEnergy v) ∧
      (∀{b₀ R ρ₀:ℝ},(∀v:V p,b₀≤‖v‖→‖v‖≤R→‖phi μ (linLoad Y v)‖≤ρ₀)→
       ∀v:V p,b₀/l≤‖v‖→‖v‖≤R/u→‖phi μ (linLoad Z v)‖≤ρ₀):=by
  intro κ K l u d Z
  let P:=nativeParent μ Y ym
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have kp:0<κ:=div_pos (mul_pos (by norm_num) (sub_pos.mpr r1)) (mul_pos (sq_pos_of_pos bp) pp)
  have Kp:0<K:=mul_pos pp Mp
  have lp:0<l:=inv_pos.mpr (sqrt_pos.mpr Kp)
  have up:0<u:=inv_pos.mpr (sqrt_pos.mpr kp)
  have Cg:physicalGram μ Y=correl P:=by
    ext i j;change _=∫x,x i*x j ∂μ.map Y
    exact (integral_map ym.aemeasurable ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable).symm
  have Csp:spectralBounds P κ K:=by
    intro v;have q:=shell_scatter_bounds μ Y ym s bp r1 variance shell v
    simpa only [Cg,κ,K,rowEnergy,GaussianOrthant.bil,mul_assoc] using q
  have ds:=EmpiricalReservoir.spectral_diagonal P Csp
  have diag(j):physicalGram μ Y j j=correl P j j:=congrFun (congrFun Cg j) j
  have pos(j):0<physicalGram μ Y j j:=by rw [diag];exact kp.trans_le (ds j).1
  have range(j):l≤d j ∧ d j≤u:=by
    dsimp only [d,l,u];rw [diag];exact ⟨inv_anti₀ (sqrt_pos.mpr (kp.trans_le (ds j).1)) (sqrt_le_sqrt (ds j).2),
      inv_anti₀ (sqrt_pos.mpr kp) (sqrt_le_sqrt (ds j).1)⟩
  have dp(j):0<d j:=lp.trans_le (range j).1
  have zm:Measurable Z:=(units_measurable d).comp ym
  let Q:=nativeParent μ Z zm
  have gZ:physicalGram μ Z=correl Q:=by
    ext i j;change _=∫x,x i*x j ∂μ.map Z
    exact (integral_map zm.aemeasurable ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable).symm
  have sim(i j):correl Q i j=(d i*d j)*correl P i j:=by
    rw [←gZ,←Cg];change (∫x,(d i*Y x i)*(d j*Y x j) ∂μ)=_
    simp_rw [show ∀x,(d i*Y x i)*(d j*Y x j)=(d i*d j)*(Y x i*Y x j) by intro x;ring,integral_const_mul]
    rfl
  have sqr(v:V p):l^2*rowEnergy v≤rowEnergy (units d v) ∧ rowEnergy (units d v)≤u^2*rowEnergy v:=by
    unfold rowEnergy;rw [Finset.mul_sum,Finset.mul_sum]
    constructor<;>apply sum_le_sum<;>intro i _
    · change l^2*v i^2≤(d i*v i)^2;rw [mul_pow];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le (range i).1 2) (sq_nonneg _)
    · change (d i*v i)^2≤u^2*v i^2;rw [mul_pow];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dp i).le (range i).2 2) (sq_nonneg _)
  have qspec:spectralBounds Q (κ*l^2) (K*u^2):=by
    intro v;have cs:=Csp (units d v)
    have bil:(∑i,∑j,v i*correl Q i j*v j)=∑i,∑j,units d v i*correl P i j*units d v j:=by
      simp_rw [sim];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;unfold units;ring
    rw [bil];have t:=sqr v
    exact ⟨(show (κ*l^2)*rowEnergy v≤κ*rowEnergy (units d v) from by rw [mul_assoc];exact mul_le_mul_of_nonneg_left t.1 kp.le).trans cs.1,
      cs.2.trans (show K*rowEnergy (units d v)≤(K*u^2)*rowEnergy v from by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left t.2 Kp.le)⟩
  obtain ⟨A,fac⟩:=EmpiricalCalibration.population_factor Q (mul_nonneg kp.le (sq_nonneg _)) qspec
  refine ⟨range,zm,fun x=>(coordinate_units_bounds (Y x) d lp.le range up.le).2,?_,A,fac.trans gZ.symm,?_,?_,?_⟩
  · intro j;change (∫x,d j*Y x j ∂μ)=0;rw [integral_const_mul,cen,mul_zero]
  · intro j;rw [fac,sim,←diag];change (sqrt (physicalGram μ Y j j))⁻¹*(sqrt (physicalGram μ Y j j))⁻¹*_=1
    rw [←sq,inv_pow,sq_sqrt (pos _).le,inv_mul_cancel₀ (pos _).ne']
  · intro v;rw [fac];simpa only [GaussianOrthant.bil,rowEnergy,mul_assoc] using qspec v
  · intro b₀ R ρ₀ gap v low high
    have bound:=coordinate_units_bounds v d lp.le range up.le
    have lo:b₀≤l*‖v‖:=by simpa only [mul_comm] using (div_le_iff₀ lp).mp low
    have hi:u*‖v‖≤R:=by simpa only [mul_comm] using (le_div_iff₀ up).mp high
    have eq:linLoad Z v=linLoad Y (units d v):=by funext x;unfold linLoad;apply sum_congr rfl;intro i _;change v i*(d i*Y x i)=(d i*v i)*Y x i;ring
    rw [eq];exact gap _ (lo.trans bound.1) (bound.2.trans hi)
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.native_shell_standardize
