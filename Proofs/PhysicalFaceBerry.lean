import CenteredFaceClass
import OrdinaryRawRate
import OrdinaryFittedSpectrum
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalReservoir
open EmpiricalCalibration EmpiricalGaussian ProjectedSandwich

/-- Berry--Esseen bound for the actual iid physical linearization of each
fitted face, at arbitrary thresholds. The original covariance is used. -/
theorem linearized_face_berry (p:ℕ)[NeZero p]{κ K M B:ℝ}(kp:0<κ)(Kp:0<K)(mp:0≤M)(bp:0≤B):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ),1≤n→∀{h:ℝ},0<h→h≤1→(n:ℝ)*h^2=1→
    ∀(P:RowLaw p),standardRows P→momentBound P 3 M→spectralBounds P κ K→
    ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→
    ∀L:Fin p→Fin p→Fin p→ℝ,(∀j i k,|L j i k|≤B)→∀t:Vec p,
    |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {z|∀j,h*(∑i,faceRow P L h (z i) j)≤t j}-
      cdf (factorLaw A) t|≤C*h:=by
  obtain ⟨J,W,jp,wp,cl⟩:=centered_face_class p kp mp bp (K:=K)
  obtain ⟨D0,d0,be⟩:=primitive_orthant_berry p (Λ:=K+κ/2) (half_pos kp) jp
  obtain ⟨G,gp,gr⟩:=gaussian_face_rate p kp Kp bp
  let C:=max (1+2*W/κ) (D0+G*(1+p*M))
  have cp:0<C:=(show 0<1+2*W/κ by positivity).trans_le (le_max_left ..)
  refine ⟨C,cp,?_⟩
  intro n hn h hp h1 sc P std mom sp A gram L l0 t
  let μ:Measure (Vec p):=P
  let Y:=faceRow P L h
  let b:=fun j=>∫x,Y x j ∂μ
  haveI:IsProbabilityMeasure μ:=P.2
  let Q:=centeredLaw μ Y (faceRow_meas P L h) b
  let u:=fun j=>t j-(n:ℝ)*h*b j
  by_cases small:h*W≤κ/2
  · obtain ⟨me,mo,co,spQ⟩:=cl P std mom sp L l0 hp h1
    have qsp:spectralBounds Q (κ/2) (K+κ/2):=spQ small
    obtain ⟨D,dg⟩:=population_factor Q (half_pos kp).le qsp
    have bnd:=be Q me mo qsp D dg n hn hp sc u
    have g:=gr n h hp h1 sc P std mom A gram (by rw [gram];exact scatter_cov_spectrum P sp)
      L l0 D (fun i j=>(congrFun (congrFun dg i) j).trans (co i j)) t
    have eq:=centered_sum_event μ Y (faceRow_meas P L h) b n h t
    rw [eq]
    have tr:=abs_add_le (cdf (sums ((Q:Measure (Vec p)).map (fun z=>h • z)) n) u-cdf (factorLaw D) u)
        (cdf (factorLaw D) u-cdf (factorLaw A) t)
    rw [sub_add_sub_cancel] at tr
    apply (tr.trans (add_le_add bnd g)).trans
    calc D0*h+G*(h*(1+(p:ℝ)*M))=(D0+G*(1+p*M))*h:=by ring
         _ ≤ C*h:=mul_le_mul_of_nonneg_right (le_max_right ..) hp.le
  · let E:Set (Fin n→Vec p):={z|∀j,h*(∑i,Y (z i) j)≤t j}
    let V:=Measure.pi (fun _:Fin n=>μ)
    haveI:IsProbabilityMeasure V:=Measure.pi.instIsProbabilityMeasure _
    have a:0≤V.real E ∧ V.real E≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
    have d:0≤cdf (factorLaw A) t ∧ cdf (factorLaw A) t≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
    have one:|V.real E-cdf (factorLaw A) t|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
    apply one.trans
    have s:1≤(2*W/κ)*h:=by rw [div_mul_eq_mul_div,le_div_iff₀ kp,one_mul];nlinarith only [(lt_of_not_ge small).le]
    exact s.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_max_left ..)) hp.le)

/-- Uniform central-range Gaussian approximation for the original maximum
of self-normalized sums, with the third absolute marginal moment alone. -/
theorem self_normalized_upper_berry (p:ℕ)[NeZero p]{κ K M T:ℝ}(kp:0<κ)(Kp:0<K)(mp:0≤M)(tp:0≤T):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 3 M→spectralBounds P κ K→
    ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→∀t:ℝ,|t|≤T→
    |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {z|maximum .upper z≤t}-
      diagonalCdf A false t|≤C/sqrt (n:ℝ):=by
  obtain ⟨D,dp,raw⟩:=raw_rate p T tp
  obtain ⟨B,bp,lin⟩:=linearized_face_berry p kp Kp mp tp
  refine ⟨D*(1+p*M)+B,by positivity,?_⟩
  intro n inst P std mom sp A gram t bt
  let h:=(sqrt (n:ℝ))⁻¹
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have n1:1≤n:=NeZero.one_le
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h1:h≤1:=(inv_le_one₀ (sqrt_pos.mpr np)).2 (by simpa using Real.sqrt_le_sqrt (by exact_mod_cast n1: (1:ℝ)≤n))
  have sc:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have first:=raw n P std mom t bt
  have cf (j i k:Fin p):|rawCoeff t j i k|≤T:=by
    dsimp only [rawCoeff];split
    · rw [abs_div];norm_num;nlinarith only [bt,tp]
    · simpa using tp
  have second:=lin n n1 hp h1 sc P std mom sp A gram (rawCoeff t) cf (fun _=>t)
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  let target:=μ.real {z|maximum .upper z≤t}
  let face:=μ.real {z|∀j,h*(∑i,faceRow P (rawCoeff t) h (z i) j)≤t}
  have tr:=abs_add_le (target-face) (face-cdf (factorLaw A) (fun _=>t))
  rw [sub_add_sub_cancel] at tr
  apply (tr.trans (add_le_add first second)).trans_eq
  change D*(h*(1+p*M))+B*h=(D*(1+p*M)+B)/sqrt (n:ℝ)
  dsimp only [h];ring
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.self_normalized_upper_berry
