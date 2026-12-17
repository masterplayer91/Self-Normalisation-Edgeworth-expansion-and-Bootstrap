import PhysicalCubicBand
import SignedNativeLaw
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalFrequency ShiftedInversion Cramer
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}

theorem gap_second_moment (μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→ℝ)(ym:Measurable Y)
    (ys:Integrable (fun x=>Y x^2) μ){t ρ:ℝ}(bound:‖phi μ (fun x=>t*Y x)‖≤ρ):
    2*(1-ρ)≤t^2*(∫x,Y x^2 ∂μ):=by
  have ce:=EmpiricalJitterRoot.cos_expect μ Y ym t ρ bound
  have ci:Integrable (fun x=>cos (t*Y x)) μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' (Real.measurable_cos.comp (measurable_const.mul ym)).aestronglyMeasurable
    (ae_of_all _ (fun x=>abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩))
  have si:Integrable (fun x=>(t^2/2)*(Y x)^2) μ:=ys.const_mul _
  have b:=integral_mono (μ:=μ) ((integrable_const (1:ℝ)).sub si) ci (fun x=>show 1-(t^2/2)*Y x^2≤cos (t*Y x) by
    convert Real.one_sub_sq_div_two_le_cos (x:=t*Y x) using 1 <;>ring)
  change (∫x,1-(t^2/2)*Y x^2 ∂μ)≤_ at b
  rw [integral_sub (integrable_const _) si,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at b
  linarith only [b,ce]

def physicalGram (μ:Measure Ω)(Y:Ω→V p):Matrix (Fin p) (Fin p) ℝ:=fun i j=>∫x,Y x i*Y x j ∂μ

theorem load_gram (μ:Measure Ω)(Y:Ω→V p)(s:∀j,MemLp (fun x=>Y x j) 2 μ)(v:V p):
    (∫x,(linLoad Y v x)^2 ∂μ)=GaussianOrthant.bil (physicalGram μ Y) v v:=by
  have point(x):(linLoad Y v x)^2=∑i,∑j,(v i*v j)*(Y x i*Y x j):=by
    simp only [linLoad,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have ij(i j):Integrable (fun x=>(v i*v j)*(Y x i*Y x j)) μ:=((s i).integrable_mul (s j)).const_mul _
  have ii(i):Integrable (fun x=>∑j,(v i*v j)*(Y x i*Y x j)) μ:=integrable_finset_sum _ (fun j _=>ij i j)
  simp_rw [point];rw [integral_finset_sum _ (fun i _=>ii i)]
  simp_rw [integral_finset_sum _ (fun j _=>ij _ j),integral_const_mul]
  unfold GaussianOrthant.bil physicalGram
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

/-- A gap at a single fixed sup-norm sphere implies a genuine, quantitative
spectral floor for the row second moment. No further cutoff on its random
fourth moment is necessary. -/
theorem shell_scatter_bounds [NeZero p](μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→V p)(ym:Measurable Y)
    (s:∀j,MemLp (fun x=>Y x j) 2 μ){b ρ M:ℝ}(bp:0<b)(r1:ρ<1)
    (variance:∀j,(∫x,(Y x j)^2 ∂μ)≤M)(gap:∀u:V p,‖u‖=b→‖phi μ (linLoad Y u)‖≤ρ):
    ∀v:V p,
      (2*(1-ρ)/(b^2*(p:ℝ)))*rowEnergy v≤GaussianOrthant.bil (physicalGram μ Y) v v ∧
      GaussianOrthant.bil (physicalGram μ Y) v v≤((p:ℝ)*M)*rowEnergy v:=by
  intro v
  have pm:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have le(j):|v j|≤‖v‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
  have e:rowEnergy v≤p*‖v‖^2:=(sum_le_sum (s:=Finset.univ) (fun j _=>show v j^2≤‖v‖^2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le j) 2)).trans_eq (by simp)
  have load2:MemLp (linLoad Y v) 2 μ:=memLp_finset_sum _ (fun i _=>(s i).const_mul (v i))
  have haveMeas: Measurable (linLoad Y v):=by unfold linLoad;apply Finset.measurable_sum;intro j _;exact measurable_const.mul ((measurable_pi_apply j).comp ym)
  rw [←load_gram μ Y s v]
  constructor
  · by_cases zero:v=0
    · simp [zero,rowEnergy,linLoad]
    have vp:0<‖v‖:=norm_pos_iff.mpr zero
    let z:=b/‖v‖
    have scale:z*‖v‖=b:=div_mul_cancel₀ _ vp.ne'
    have rho:=gap (z • v) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos bp vp),scale])
    have eq:(linLoad Y (z • v))=(fun x=>z*linLoad Y v x):=funext (load_smul Y v z)
    rw [eq] at rho
    have low:=gap_second_moment μ _ haveMeas load2.integrable_sq rho
    have normfact:2*(1-ρ)*‖v‖^2≤b^2*(∫x,(linLoad Y v x)^2 ∂μ):=by
      have k:=mul_le_mul_of_nonneg_right low (sq_nonneg ‖v‖)
      convert k using 1 <;>dsimp only [z] <;>field_simp [vp.ne'] <;>ring
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (sq_pos_of_pos bp) pm)]
    nlinarith only [mul_le_mul_of_nonneg_left e (by linarith:0≤2*(1-ρ)),mul_le_mul_of_nonneg_right normfact pm.le]
  · have yi:Integrable (fun x=>∑j,(Y x j)^2) μ:=integrable_finset_sum _ (fun j _=>(s j).integrable_sq)
    have high:=integral_mono (μ:=μ) load2.integrable_sq (yi.const_mul (rowEnergy v)) (fun x=>Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Y x))
    change (∫x,(linLoad Y v x)^2 ∂μ)≤∫x,rowEnergy v*(∑j,(Y x j)^2) ∂μ at high
    rw [integral_const_mul,integral_finset_sum _ (fun j _=>(s j).integrable_sq)] at high
    have tot:(∑j,∫x,(Y x j)^2 ∂μ)≤p*M:=(sum_le_sum (s:=Finset.univ) (fun j _=>variance j)).trans_eq (by simp)
    exact high.trans ((mul_le_mul_of_nonneg_left tot (energy_nonneg _)).trans_eq (mul_comm ..))
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.shell_scatter_bounds
