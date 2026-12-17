import OrdinaryTaylorScatter
import OrdinaryFittedSpectrum
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalPrice EmpiricalGaussian
open GaussianOrthant (bil)

theorem critical_range (p:ℕ){η:ℝ}(ep:0<η)(el:η≤1/2):
    ∃B:ℝ,0<B ∧ ∀(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ), (∀i,(A*A.transpose) i i=1)→
      ∀a∈Icc η (1-η), diagonalCdf A false (critical A false a)=a→|critical A false a|≤B:=by
  obtain ⟨L,U,LU,_,ends⟩:=central_band p ep el false
  refine ⟨1+|L|+|U|,by positivity,?_⟩
  intro A da a ha rank
  have mono:Monotone (diagonalCdf A false):=fun x y xy=>measureReal_mono (fun z v i=>(v i).trans xy)
  have lo:L≤critical A false a:=by
    by_contra n;have b:=mono (lt_of_not_ge n).le;rw [rank] at b;linarith only [b,(ends A da).1,ha.1]
  have hi:critical A false a≤U:=by
    by_contra n;have b:=mono (lt_of_not_ge n).le;rw [rank] at b;linarith only [b,(ends A da).2,ha.2]
  exact abs_le.mpr ⟨by linarith [neg_abs_le L,abs_nonneg U],by linarith [le_abs_self U,abs_nonneg L]⟩

def fitL {p:ℕ}(R:Entries p)(a:ℝ)(j:Fin p):Fin p→Fin p→ℝ:=
  coefs (fderiv ℝ (fittedThreshold j) (R,a))

def sampleFactor {n p:ℕ}(x:Rows n p):Matrix (Fin p) (Fin p) ℝ:=
  factorOf (Matrix.of (CubeDensityChart.corrEntries (inSample x)))

theorem factor_corr {n p:ℕ}[NeZero n](x:Rows n p){κ K:ℝ}(kp:0<κ)(sp:spectralBounds (standardizedFitted x (varianceScale x)) κ K):
    gram (sampleFactor x)=Matrix.of (CubeDensityChart.corrEntries (inSample x)):=by
  let D:=standardizedFitted x (varianceScale x)
  have sym:(Matrix.of (correl D)).transpose=Matrix.of (correl D):=by ext i j;dsimp [correl];simp_rw [mul_comm]
  have eq:=gram_factorOf (Matrix.of (correl D)) (ps_of_spectrum _ sym kp.le (scatter_cov_spectrum D sp))
  dsimp only [D] at eq;rw [normalized_cov] at eq;exact eq

/-- On the single good full sample, the actual empirical-normal critical
value (including standardization with the centered scatter) has precisely
the correct bounded linear coefficients and a quadratic remainder. All
constants including the good-event radius are uniform before P and n. -/
theorem uniform_fitted_face (p:ℕ){κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(el:η≤1/2):
    ∃r C B:ℝ,0<r ∧ r≤1/32 ∧ 0<C ∧ 0<B ∧ ∀{m k:ℕ}[NeZero (m+k)](P:RowLaw (p+1)){M h:ℝ},
      standardRows P→momentBound P 3 M→spectralBounds P κ K→0<h→((m+k:ℕ):ℝ)*h^2=1→
      ∀a∈Icc η (1-η),
      let R:=correl P;let t:=upperScatterRadius (R,a);let L:=fitL R a
      (∀j i l,|L j i l|≤C) ∧ ∀z:Rows m (p+1)×Rows k (p+1),z∉badFit P h r→
      let x:=glue m k z;let S:=inSample x;let q:=critical (sampleFactor x) false a
      spectralBounds (standardizedFitted x (varianceScale x)) (κ/2) (K+κ/2) ∧
      gram (sampleFactor x)=Matrix.of (CubeDensityChart.corrEntries S) ∧
      (∀j,gram (sampleFactor x) j j=1) ∧ |q|≤B ∧
      ∀j,|h*columnNorm x j*q-t-∑i,∑l,L j i l*(scatterMark P h i l z.1+scatterMark P h i l z.2)|≤
        C*((∑i,∑l,(scatterMark P h i l z.1+scatterMark P h i l z.2)^2)+
           (∑i,(meanMark h i z.1+meanMark h i z.2)^2)):=by
  obtain ⟨d,H,dp,H0,taylor⟩:=fitted_uniform_taylor p (B:=1) kp Kp ep el
  obtain ⟨B,Bp,crit⟩:=critical_range p ep el
  let w:=κ/(72*(p+1:ℕ))
  have wp:0<w:=by dsimp [w];positivity
  obtain ⟨r,rp,r1,rr⟩:=choose_radius (lt_min dp wp)
  let C:=1+3*H+2*B
  refine ⟨r,C,B,rp,r1,by dsimp [C];positivity,Bp,?_⟩
  intro m k inst P M h std mom spec hp norm a aI R t L
  have xR:(R,a)∈spectralClass (p+1) κ K η 1:=center_spectral_class P std mom spec ep aI
  have Hc:H≤C:=by dsimp only [C];linarith only [H0,Bp]
  have lin(j):‖fderiv ℝ (fittedThreshold j) (R,a)‖≤H:=(taylor j (R,a) xR).1
  refine ⟨(fun j i l=>(coefs_bound _ i l).trans ((lin j).trans Hc)),?_⟩
  intro z safe x S q
  let V:=rawSecond h x
  let m₀:=rawMean h x
  let δ:=V-R
  let D:=foldWidth P h z.1+foldWidth P h z.2
  obtain ⟨um,Dsmall,_,mean,close,diag,_⟩:=regular_fit (M:=M) P std hp norm rp r1 z safe
  change D<r at Dsmall
  have d0:0≤2*D:=(sq_nonneg _).trans (mean 0)
  have qR:=sqrt_le_sqrt (by linarith only [Dsmall]:2*D≤2*r)
  have δe:(sqrt (2*D)+2*D)≤min d w:=(by linarith only [qR,Dsmall,rr])
  have absb:36*((p+1:ℕ):ℝ)*(sqrt (2*D)+2*D)≤κ/2:=by
    have eq:36*((p+1:ℕ):ℝ)*w=κ/2:=by dsimp [w];push_cast;field_simp;ring
    exact (mul_le_mul_of_nonneg_left (δe.trans (min_le_right ..)) (by positivity)).trans_eq eq
  have sp:=fitted_spectrum P std mom spec (add_nonneg (sqrt_nonneg _) d0) absb x (fun j=>(diag j).1) close
  let A:=sampleFactor x
  have gs:gram A=Matrix.of (CubeDensityChart.corrEntries S):=factor_corr x (half_pos kp) sp
  have corr:gram A=correl (standardizedFitted x (varianceScale x)):=by rw [normalized_cov];exact gs
  have dS(j):0<S j j:=lt_of_lt_of_le (by norm_num:0<(1/4:ℝ)) (diag j).1
  have stdS:=standardizedFitted_std x dS
  have dA(j):gram A j j=1:=by rw [corr];exact (stdS j).2
  have spA:spectrum (gram A) (κ/2) (K+κ/2):=by rw [corr];exact scatter_cov_spectrum _ sp
  have qeq:upperScatterRadius (S,a)=q:=(scatterRadius_smooth 1 (by decide) A S dS gs (half_pos kp) (by positivity) spA ep el aI).2
  obtain ⟨_,_,cg⟩:=corr_critical p false ep el (half_pos kp) (add_pos Kp (half_pos kp))
  have qq:= (cg A A dA dA spA spA 0 (by norm_num) (fun _ _=>by simp) a aI a aI).1
  have qB:|q|≤B:=crit A dA a aI qq
  refine ⟨sp,gs,dA,qB,?_⟩
  intro j
  let J:=fderiv ℝ (fittedThreshold j) (R,a)
  have nd:‖S-R‖≤sqrt (2*D)+2*D:=by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (sqrt_nonneg _) d0)).2;intro i
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (sqrt_nonneg _) d0)).2;intro l
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using close i l
  have mag:‖((S-R,0):Entries (p+1)×ℝ)‖≤d:=by rw [Prod.norm_def,norm_zero];exact max_le (nd.trans (δe.trans (min_le_left ..))) dp.le
  have tay:|fittedThreshold j (S,a)-fittedThreshold j (R,a)-J (S-R,0)|≤H*‖S-R‖^2:=by
    have b:=(taylor j (R,a) xR).2 (S-R,0) mag
    simpa only [Prod.mk_add_mk,add_sub_cancel,add_zero,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using b
  have m1:‖m₀‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i;rw [Real.norm_eq_abs]
    have w:=mean i;change m₀ i^2≤2*D at w
    have v:=sqrt_le_sqrt w;rw [sqrt_sq_eq_abs] at v
    exact v.trans (by simpa using sqrt_le_sqrt (by linarith only [Dsmall,r1]:2*D≤1))
  have dEq:S=V-outer m₀:=by ext i l;exact (inSample_raw h norm x i l)
  have t0:fittedThreshold j (R,a)=t:=by dsimp only [fittedThreshold];change sqrt (correl P j j)*t=t;rw [(std j).2,sqrt_one,one_mul]
  have δij(i l):δ i l=scatterMark P h i l z.1+scatterMark P h i l z.2:=by
    change rawSecond h x i l-correl P i l=_;have eq:rawSecond h x i l=_:=(sample_mark_id P norm z um i l).1;rw [eq];ring
  have mi(i):m₀ i=meanMark h i z.1+meanMark h i z.2:=(sample_mark_id P norm z um i i).2.1
  have rec:=scatter_taylor R V m₀ a t j δ S J rfl dEq H0 Bp.le m1 (diag j).1
    ((show 0≤(1/2:ℝ) by norm_num).trans (diag j).2.1) t0 (lin j) (qeq ▸ qB) tay
  rw [qeq,←rawSecond_norm x hp j] at rec
  simp_rw [δij,mi] at rec
  apply rec.trans;apply mul_le_mul_of_nonneg_right _ (add_nonneg (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
  dsimp only [C];linarith
end SelfNormalized.OrdinaryCLT
