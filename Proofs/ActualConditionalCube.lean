import RawCubeFiniteWindow
import EmpiricalScaleEquivariance
import FittedCubeTrial
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification EmpiricalGaussian EmpiricalRankEvents
open EmpiricalMoments CubeDensityChart EmpiricalTwoBands EmpiricalReservoir OrdinaryCLT
open PolynomialBandShift (Frame)

theorem absolute_cutoff_measurable {n p:ℕ}[NeZero n][NeZero p]{a:ℝ}(ap:0<a)(au:a≤1):
    Measurable (fun x:Rows n p=>cutoff empirical .absolute x a):=by
  apply measurable_of_Iic
  intro t
  have eq:(fun x:Rows n p=>cutoff empirical .absolute x a) ⁻¹' Iic t=
      {x|a≤FiniteEmpiricalQuantile.mass (fun i:Labels n=>maximum .absolute (selected x i)≤t)}:=by
    ext x;exact FiniteEmpiricalQuantile.left_le_iff _ _ ap au
  rw [eq]
  apply measurableSet_le measurable_const
  apply finite_mass_measurable
  exact fun i=>measurableSet_le ((maximum_measurable .absolute).comp (selected_measurable i)) measurable_const

theorem absolute_cutoff_nonnegative {n p:ℕ}[NeZero n][NeZero p](x:Rows n p){a:ℝ}(ap:0<a)(au:a≤1):
    0≤cutoff empirical .absolute x a:=by
  apply (FiniteEmpiricalQuantile.le_left_iff (fun i:Labels n=>maximum .absolute (selected x i)) 0 ap au).2
  change EmpiricalCalibration.freq (fun i:Labels n=>maximum .absolute (selected x i)<0)<a
  rw [EmpiricalCalibration.freq_empty _ (fun i=>?_)]
  · exact ap
  · intro neg
    have b:= (maximum_le_iff .absolute (selected x i) (maximum .absolute (selected x i))).1 le_rfl (Classical.arbitrary (Fin p))
    exact (not_lt_of_ge ((abs_nonneg _).trans b)) neg

def sampleRawGram {n p:ℕ}(x:Rows n p)(i j:Fin p):ℝ:=(n:ℝ)⁻¹*∑k,x k i*x k j

theorem sample_centering {n p:ℕ}[NeZero n](x:Rows n p)(a:ℝ):
    centeredEntries (sampleRawGram x,fittedMean x,a) = inSample x:=by
  let h:=(sqrt (n:ℝ))⁻¹
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have inv:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  have nn:(n:ℝ)*h^2=1:=by rw [inv,mul_inv_cancel₀ np.ne']
  apply funext;intro i;apply funext;intro j
  rw [inSample_raw h nn x];dsimp only [centeredEntries,sampleRawGram,OrdinaryCLT.rawSecond,OrdinaryCLT.rawMean,fittedMean]
  simp only [inv,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]

theorem standardized_cube_labels {n p:ℕ}[NeZero n][NeZero p](x:Rows n p)(pos:∀i,0 < inSample x i i)(t:ℝ):
  (Measure.pi (fun _:Fin n=>EmpiricalTube.fitted x)).real {y|maximum .absolute y≤t} =
  (Measure.pi (fun _:Fin n=>indexLaw n)).real {z|maximum .absolute (fun i=>cubeRows x (z i))≤t}:=by
  let mE:=measurableSet_le (maximum_measurable (n:=n) (p:=p) .absolute) (measurable_const (a:=t))
  let mp:MeasurePreserving (selected x) (Measure.pi (fun _:Fin n=>indexLaw n)) (Measure.pi (fun _:Fin n=>EmpiricalTube.fitted x)):=
    measurePreserving_pi _ _ (f:=fun _:Fin n=>centered x) (fun _=>⟨measurable_of_finite _,rfl⟩)
  rw [←mp.measureReal_preimage mE.nullMeasurableSet]
  congr 1;ext z
  change maximum .absolute (selected x z)≤t ↔ maximum .absolute (scaleArray (varianceScale x) (selected x z))≤t
  rw [scaled_maximum (varianceScale x) (fun i=>inv_pos.mpr (sqrt_pos.mpr (pos i))) .absolute (selected x z)]

/-- The actual observed ordinary quantile, multiplied by the corresponding raw
sample standard deviation. Two trials inside a bounded Gaussian-radius
interval suffice even when the empirical distribution has ties. -/
theorem conditional_cube_cdf_cutoff (p:ℕ){η κ K:ℝ}
    (ep:0<η)(el:η≤1/2)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1)),
    (∀i,1/4 ≤ inSample x i i)→(∀i,1/2≤varianceScale x i)→
    ‖fittedMean x‖≤1→spectralBounds (standardizedFitted x (varianceScale x)) κ K→
    ∀{ε:ℝ},0<ε→ε≤η/4→
    (∀t∈Icc 0 (sqrt (((p+1:ℕ):ℝ)/(η/2))),|(Measure.pi (fun _:Fin n=>EmpiricalTube.fitted x)).real
       {y|maximum .absolute y≤t}-diagonalCdf (sampleFactor x) true t|≤ε)→
    ∀a∈Icc η (1-η),∀j,|cutoff empirical .absolute x a*sqrt (sampleRawGram x j j)-
       fittedGaussianFace j (sampleRawGram x,fittedMean x,a)|≤C*ε:=by
  let e:=η/2
  have e0:0<e:=half_pos ep
  have e1:e≤1/2:=by dsimp only [e];linarith only [el]
  obtain ⟨V,vp,quant⟩:=actual_table_radius p e0 e1 kp Kp
  refine ⟨3*V,by positivity,?_⟩
  intro n inst x floor scale avg sp ε εp small raw a ac j
  let A:=sampleFactor x
  have pos(i):0 < inSample x i i:=lt_of_lt_of_le (by norm_num:0<(1/4:ℝ)) (floor i)
  have sv:=standardizedFitted_std x pos
  have cv:A*A.transpose=Matrix.of (corrEntries (inSample x)):=factor_corr x kp sp
  have cg:A*A.transpose=correl (standardizedFitted x (varianceScale x)):=by rw [normalized_cov];exact cv
  have dA:∀j,(A*A.transpose) j j=1:=by rw [cg];exact fun j=>(sv j).2
  have spA:spectrum (A*A.transpose) κ K:=by rw [cg];exact scatter_cov_spectrum _ sp
  have al:a∈Icc e (1-e):=by constructor <;>dsimp only [e] <;>linarith only [ac.1,ac.2,ep]
  have zl:a-2*ε∈Icc e (1-e):=by constructor <;>dsimp only [e] <;>linarith only [ac.1,ac.2,εp,small,ep]
  have zh:a+2*ε∈Icc e (1-e):=by constructor <;>dsimp only [e] <;>linarith only [ac.1,ac.2,εp,small,ep]
  have cdf(z:ℝ)(zI:z∈Icc e (1-e)):
      |(Measure.pi (fun _:Fin n=>EmpiricalTube.fitted x)).real {y|maximum .absolute y≤factorRadius A z}-
        diagonalCdf A true (factorRadius A z)|≤ε:=by
    obtain ⟨_,nn,ub,_⟩:=gaussian_cube_level A dA e0 (e0.trans_le zI.1) zI.2
    exact raw _ ⟨nn,ub⟩
  have qe:=quant x A dA spA al εp zl zh (fun z hz=>cdf z (by simp only [mem_insert_iff,mem_singleton_iff] at hz;rcases hz with rfl|rfl;exact zl;exact zh))
  have radius:scatterRadius (p+1) (inSample x,a)=factorRadius A a:=
    (scatter_smooth_gaussian p 1 (by decide) A _ pos cv kp Kp ep (ep.trans_le ac.1) ac.2 spA).2
  have cen:=sample_centering x a
  have dj:=congrFun (congrFun cen j) j
  change sampleRawGram x j j-fittedMean x j*fittedMean x j=inSample x j j at dj
  have mag:|fittedMean x j|≤1:=(OrdinaryCLT.abs_coord _ _).trans avg
  have up:sqrt (inSample x j j)≤2:=by
    have h:=scale j;change 1/2≤(sqrt (inSample x j j))⁻¹ at h
    rw [inv_eq_one_div,le_div_iff₀ (sqrt_pos.mpr (pos j))] at h;linarith
  have square:inSample x j j≤4:=by
    have q:=pow_le_pow_left₀ (sqrt_nonneg _) up 2;rw [sq_sqrt (pos j).le] at q;norm_num at q;exact q
  have ub:sqrt (sampleRawGram x j j)≤3:=by
    apply (sqrt_le_iff).2;refine ⟨by norm_num,?_⟩
    nlinarith only [dj,square,sq_le_sq' (abs_le.mp mag).1 (abs_le.mp mag).2]
  unfold fittedGaussianFace
  rw [cen,radius,show cutoff empirical .absolute x a*sqrt (sampleRawGram x j j)-
      sqrt (sampleRawGram x j j)*factorRadius A a=(cutoff empirical .absolute x a-factorRadius A a)*sqrt (sampleRawGram x j j) by ring,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul qe ub (sqrt_nonneg _) (mul_nonneg vp.le εp.le)).trans_eq (by ring)
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.conditional_cube_cdf_cutoff
