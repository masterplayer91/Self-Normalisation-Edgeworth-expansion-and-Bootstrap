import ScaledMonomialWindow
import RawCubeMomentBudget
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalRankEvents EmpiricalMoments EmpiricalCube
open EmpiricalTwoBands EmpiricalFrequency TrueBoundedComponent PolynomialBandShift CubeDensityChart EmpiricalGaussian
variable {p k n:ℕ}[NeZero p][NeZero n]

def cubeRows (x:Rows n p)(i:Fin n):Vec p:=units (varianceScale x) (centered x i)
def cubeRadius (x:Rows n p)(i:Fin n):ℝ:=1+‖cubeRows x i‖
def cubePrice (x:Rows n p):ℝ:=625*((n:ℝ)⁻¹)*(1+(n:ℝ)⁻¹*∑i,‖x i‖^4)

theorem fitted_cube_trial (x:Rows n p)(F:Frame p k 2){κ Λ b ρ:ℝ}
    (kp:0<κ)(avg:‖fittedMean x‖≤1)(floor:∀j,0 < inSample x j j)
    (scale:∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2)
    (sp:spectralBounds (standardizedFitted x (varianceScale x)) κ Λ)
    (maxrow:∀i,(sqrt (n:ℝ))⁻¹*‖x i‖≤1)
    (window:∀t∈band b (2*maxFreq n p),
      ‖∫i,liftedPhase (fun j y=>features F j (cubeRows x y)) t i ∂indexLaw n‖≤ρ):
    RawTrialModel (n:=n) (indexLaw n) (cubeRows x) (cubeRadius x) (sampleFactor x) F
      5 (2*(1+p)) 1 b ρ κ Λ (cubePrice x):=by
  let Q:=standardizedFitted x (varianceScale x)
  let h:=(sqrt (n:ℝ))⁻¹
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h1:h≤1:=(inv_le_one₀ (sqrt_pos.mpr np)).2 (by simpa using sqrt_le_sqrt (by exact_mod_cast NeZero.one_le: (1:ℝ)≤n))
  have ns:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have h2:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  have h4:(n:ℝ)*h^4=(n:ℝ)⁻¹:=by rw [show h^4=h^2*h^2 by ring,←mul_assoc,ns,one_mul,h2]
  have sc(j):|varianceScale x j|≤2:=by rw [abs_of_nonneg (by linarith only [(scale j).1])];exact (scale j).2
  have std:=standardizedFitted_std x floor
  have fac:(sampleFactor x)*(sampleFactor x).transpose=correl Q:=by rw [show correl Q=_ from normalized_cov x];exact factor_corr x kp sp
  have cap:=correlation_entry_le_one Q std (standardFitted_moment x (varianceScale x) (by norm_num:0≤(2:ℝ)) sc)
  have gram(i j): (∫s,cubeRows x s i*cubeRows x s j ∂indexLaw n)=correl Q i j:=by
    change _=∫y,y i*y j ∂(indexLaw n).map (cubeRows x)
    exact (integral_map (measurable_of_finite (cubeRows x)).aemeasurable ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable).symm
  have mean(j): (∫s,cubeRows x s j ∂indexLaw n)=0:=by
    have a: (∫y,y j ∂(indexLaw n).map (cubeRows x))=0:=(std j).1
    exact (integral_map (measurable_of_finite (cubeRows x)).aemeasurable (show Measurable (fun y:Vec p=>y j) from measurable_pi_apply j).aestronglyMeasurable).symm.trans a
  have cabs(i):‖cubeRows x i‖≤2*(‖x i‖+1):=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro j
    have id:centered x i j=x i j-fittedMean x j:=by dsimp only [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
    change |varianceScale x j*centered x i j|≤_
    rw [abs_mul,id];apply mul_le_mul (sc _) _ (abs_nonneg _) (by norm_num)
    exact (abs_sub ..).trans (add_le_add (abs_coord _ _) ((abs_coord _ _).trans avg))
  have int2: (∫i,‖cubeRows x i‖^2 ∂indexLaw n)≤p:=by
    have d(i):‖cubeRows x i‖^2≤∑j,(cubeRows x i j)^2:=by
      exact radial_sq (cubeRows x i)
    apply (integral_mono (μ:=indexLaw n) Integrable.of_finite Integrable.of_finite d).trans
    rw [integral_finset_sum _ (fun j _=>Integrable.of_finite)]
    simp only [pow_two,gram,(std _).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have dj(j):correl Q j j=1:=(std j).2
    simp only [dj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,le_rfl]
  have r4(i):cubeRadius x i^4≤625*(1+‖x i‖^4):=by
    have a:cubeRadius x i≤3+2*‖x i‖:=by dsimp only [cubeRadius];linarith only [cabs i]
    have nn:0≤cubeRadius x i:=by dsimp only [cubeRadius];positivity
    by_cases g:1≤‖x i‖
    · have e:cubeRadius x i≤5*‖x i‖:=by linarith only [a,g]
      have w:=pow_le_pow_left₀ nn e 4;rw [mul_pow] at w;nlinarith only [w]
    · have e:cubeRadius x i≤5:=by linarith only [a,lt_of_not_ge g]
      nlinarith only [pow_le_pow_left₀ nn e 4,pow_nonneg (norm_nonneg (x i)) 4]
  refine ⟨measurable_of_finite _,measurable_of_finite _,?_,?_,mean,?_,?_,?_,?_,?_,?_,?_,window⟩
  · rw [fac];apply (pi_norm_le_iff_of_nonneg zero_le_one).2;intro i
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j=>cap i j)
  · intro j;exact (integrable_norm_rpow_iff (measurable_of_finite _).aestronglyMeasurable (by norm_num) (by norm_num)).1 Integrable.of_finite
  · intro i j;rw [gram,fac]
  · intro i;rw [fac];exact (std i).2
  · rw [fac];exact scatter_cov_spectrum Q sp
  · intro i;refine ⟨by dsimp only [cubeRadius];linarith only [norm_nonneg (cubeRows x i)],?_,by dsimp only [cubeRadius];linarith⟩
    change h*(1+‖cubeRows x i‖)≤5
    have w:=mul_le_mul_of_nonneg_left (cabs i) hp.le;nlinarith only [w,maxrow i,h1]
  · unfold cubePrice
    have v:0≤(n:ℝ)⁻¹*∑i,‖x i‖^4:=by positivity
    nlinarith only [mul_nonneg (inv_nonneg.mpr np.le) v,inv_nonneg.mpr np.le]
  · change n*(∫i,(h*cubeRadius x i)^2 ∂indexLaw n)≤_
    simp_rw [mul_pow];rw [integral_const_mul,←mul_assoc,ns,one_mul]
    have bd(i):cubeRadius x i^2≤2*(1+‖cubeRows x i‖^2):=by dsimp only [cubeRadius];nlinarith only [sq_nonneg (‖cubeRows x i‖-1)]
    apply (integral_mono Integrable.of_finite Integrable.of_finite bd).trans
    rw [integral_const_mul,integral_add (integrable_const _) Integrable.of_finite,integral_const];simp
    linarith only [int2]
  · change n*(∫i,(h*cubeRadius x i)^4 ∂indexLaw n)≤_
    simp_rw [mul_pow];rw [integral_const_mul,←mul_assoc,h4]
    apply (mul_le_mul_of_nonneg_left (integral_mono (μ:=indexLaw n) Integrable.of_finite Integrable.of_finite r4) (inv_nonneg.mpr np.le)).trans
    rw [integral_const_mul,integral_add (integrable_const _) Integrable.of_finite,integral_const,index_real]
    simp only [measureReal_univ_eq_one,one_smul,cubePrice,markFrac];exact le_of_eq (by ring)
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fitted_cube_trial
