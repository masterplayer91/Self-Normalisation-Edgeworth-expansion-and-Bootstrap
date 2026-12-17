import OrdinaryFittedTaylor
import OrdinaryRawRate
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalPrice EmpiricalGaussian EmpiricalTube EmpiricalRankEvents

def conditionalBudget {n p:ℕ}(x:Rows n p):ℝ:=1+((p:ℝ)*64)*((n:ℝ)⁻¹*∑i,‖x i‖^3)

def linearCDF {n p:ℕ}[NeZero n](P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ)(t:ℝ):ℝ:=
  let h:=(sqrt (n:ℝ))⁻¹
  (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {z|∀j,h*(∑i,faceRow P L h (z i) j)≤t}

/-- Converting an orthant approximation of the *linearized fitted row* into
exact conditional quantile brackets. All constants are uniform before the
data and the random third moment, and the latter appears only linearly. -/
theorem actual_conditional_bracket (p:ℕ){η κ K V:ℝ}(ep:0<η)(el:η≤1/2)(kp:0<κ)(Kp:0<K)(V0:0≤V):
    ∃H G:ℝ,0<H ∧ 0<G ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1)),
    let A:=sampleFactor x;let Q:=standardizedFitted x (varianceScale x);let h:=(sqrt (n:ℝ))⁻¹
    (∀i,1/4 ≤ inSample x i i)→spectralBounds Q κ K→
    (∀b∈Icc (η/2) (1-η/2),let t:=critical A false b
      |linearCDF (n:=n) Q (rawCoeff t) t-diagonalCdf A false t|≤V*(h*conditionalBudget x))→
    G*(h*conditionalBudget x)≤η/4→∀a∈Icc η (1-η),
      empirical x {z|maximum .upper z≤critical A false a-H*(h*conditionalBudget x)}<a ∧
      a≤empirical x {z|maximum .upper z≤critical A false a+H*(h*conditionalBudget x)}:=by
  let η₀:=η/2
  have e0:0<η₀:=half_pos ep
  have e1:η₀≤1/2:=by dsimp only [η₀];linarith only [el]
  obtain ⟨T,Tp,bCrit⟩:=critical_range p e0 e1
  obtain ⟨B,Bp,raw⟩:=raw_rate (p+1) T Tp.le
  obtain ⟨D,Dp,rank⟩:=empirical_parent_bracket p e0 e1 kp Kp
  let G:=B+V
  have Gp:0<G:=add_pos_of_pos_of_nonneg Bp V0
  refine ⟨D*G,G,by positivity,Gp,?_⟩
  intro n inst x A Q h diag sp lin small a aI
  have dS(i):0 < inSample x i i:=lt_of_lt_of_le (by norm_num:0<(1/4:ℝ)) (diag i)
  have std:=standardizedFitted_std x dS
  have gs:gram A=Matrix.of (CubeDensityChart.corrEntries (inSample x)):=factor_corr x kp sp
  have map:gram A=correl Q:=by dsimp only [Q];rw [normalized_cov];exact gs
  have diagA(j):gram A j j=1:=by rw [map];exact (std j).2
  have spA:spectrum (gram A) κ K:=by rw [map];exact scatter_cov_spectrum Q sp
  let M:=64*((n:ℝ)⁻¹*∑i,‖x i‖^3)
  have budget:1+((p+1:ℕ):ℝ)*M=conditionalBudget x:=by dsimp [M,conditionalBudget];ring
  have du(i):|varianceScale x i|≤2:=by
    have sg:1/2≤sqrt (inSample x i i):=by
      have b:=sqrt_le_sqrt (diag i)
      rw [show (1/4:ℝ)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)] at b;exact b
    have pp:=sqrt_pos.mpr (dS i);dsimp only [varianceScale];rw [abs_of_nonneg (inv_nonneg.mpr pp.le),inv_eq_one_div,div_le_iff₀ pp];linarith only [sg]
  have moment:momentBound Q 3 M:=by
    have v:=standardFitted_moment x (varianceScale x) (by norm_num:0≤(2:ℝ)) du;norm_num at v;exact v
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast NeZero.pos n))
  have bud0:0<conditionalBudget x:=by dsimp [conditionalBudget];positivity
  let E:=G*(h*conditionalBudget x)
  have eP:0<E:=mul_pos Gp (mul_pos h0 bud0)
  have lo:η₀≤a-2*E:=by dsimp only [η₀];change E≤η/4 at small;linarith only [aI.1,small]
  have hi:a+2*E≤1-η₀:=by dsimp only [η₀];change E≤η/4 at small;linarith only [aI.2,small]
  have bounds(c)(cI:c∈Icc η₀ (1-η₀)):
      |(Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤critical A false c}-
           diagonalCdf A false (critical A false c)|≤E:=by
    let t:=critical A false c
    obtain ⟨_,_,eq⟩:=corr_critical p false e0 e1 kp Kp
    have mass:diagonalCdf A false t=c:=(eq A A diagA diagA spA spA 0 (by norm_num) (fun _ _=>by simp) c cI c cI).1
    have tBound:=bCrit A diagA c cI mass
    have rq:=raw n Q std moment t tBound
    change |(Measure.pi (fun _:Fin n=>(Q:Measure (Vec (p+1))))).real {y|maximum .upper y≤t}-linearCDF (n:=n) Q (rawCoeff t) t|≤B*(h*(1+((p+1:ℕ):ℝ)*M)) at rq
    rw [budget] at rq
    have ca:=lin c cI
    change |linearCDF (n:=n) Q (rawCoeff t) t-diagonalCdf A false t|≤V*(h*conditionalBudget x) at ca
    have ms:MeasurableSet {y:Rows n (p+1)|maximum .upper y≤t}:=measurableSet_le (maximum_measurable _) measurable_const
    change |(Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤t}-diagonalCdf A false t|≤E
    rw [←fitted_exact x _ ms,standardizedFitted_cdf x (varianceScale x) (fun i=>inv_pos.mpr (sqrt_pos.mpr (dS i)))]
    apply (abs_sub_le _ (linearCDF (n:=n) Q (rawCoeff t) t) _).trans ((add_le_add rq ca).trans_eq ?_)
    dsimp [E,G];ring
  have res:=rank x A diagA spA eP lo hi bounds
  change _ ∧ _ at res
  rw [show (D*G)*(h*conditionalBudget x)=D*E by dsimp [E];ring];exact res
end SelfNormalized.OrdinaryCLT
