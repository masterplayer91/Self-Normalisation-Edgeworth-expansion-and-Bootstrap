import FittedSymbolNormalization
open MeasureTheory Real Finset Set
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeTensorMoments CubeDensityChart OrdinaryCLT EmpiricalCube EmpiricalOrdinary EmpiricalGaussian
open PolynomialBandShift (Frame)
open EmpiricalPrice (cubeParent)

def loadedState {n p k}(F:Frame p k 4)(h a:ℝ)(x:Rows n p):EV k×(ℝ×ℝ):=
  (qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h (∑i,physicalLift F h (x i)),(h,a))
theorem loaded_chart {n p k}(F:Frame p k 4)(h a:ℝ)(x:Rows n p):
    packedChart F (loadedState F h a x)=((obsData h x,h),a):=by
  unfold packedChart loadedState;rw [gather_sample_exact]

theorem physical_cube_rule {n p k}[NeZero p](F:Frame p k 4)(h:ℝ)(hp:0<h)(x:Rows n p)
    (pos:∀i,0<V₂ h x i i)(t:ℝ):maximum .absolute x≤t ↔
    ∀j,|(∑i,physicalLift F h (x i)) (packedLin F j)|≤sqrt (V₂ h x j j)*t:=by
  rw [maximum_le_iff];apply forall_congr';intro j
  have num:(∑i,physicalLift F h (x i)) (packedLin F j)=h*∑i,x i j:=by
    have a:=map_sum (EuclideanSpace.proj (𝕜:=ℝ) (packedLin F j)) (fun i:Fin n=>physicalLift F h (x i)) univ
    change (∑i,physicalLift F h (x i)) (packedLin F j)=∑i,physicalLift F h (x i) (packedLin F j) at a
    rw [a,Finset.mul_sum];apply sum_congr rfl;intro i _
    unfold physicalLift;rw [packedLin,(packed_scaled_slot F (by decide:0<1) (by decide) _ h _).1]
    change h^(1-1)*(h*PolynomialBandShift.features F (packedLin F j) (x i))=_
    simp [packed_linear]
  have den:sqrt (V₂ h x j j)=h*columnNorm x j:=by
    unfold V₂ columnNorm;simp only [←sq,sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
  have dn:0<columnNorm x j:=by
    have a:=sqrt_pos.mpr (pos j);rw [den] at a;exact pos_of_mul_pos_right a hp.le
  change |(∑i,x i j)/columnNorm x j|≤t↔_
  rw [num,den,abs_div,abs_of_pos dn,div_le_iff₀ dn,abs_mul,abs_of_pos hp]
  calc _ ↔ h*|∑i,x i j|≤h*(t*columnNorm x j) := (mul_le_mul_iff_of_pos_left hp).symm
       _ ↔ _ := by rw [show h*(t*columnNorm x j)=(h*columnNorm x j)*t by ring]

/-- Outside the observed localization event the retained, normalized physical
width is exact. A perturbation of size s J in probability units changes each
physical face by at most a deterministic constant times |s| J. -/
theorem native_fitted_width_agreement (p:ℕ){η κ K:ℝ}(ep:0<η)(eu:η≤1/2)(kp:0<κ)(Kp:0<K):
    ∃L:ℝ,0<L ∧ ∀{n k:ℕ}[NeZero n](F:Frame (p+1) k 4)(B:RankSymbol (p+1))(flag:Bool)
    (c:Family0 (p+1))(k4:Family4 (p+1))(g:Family33 (p+1))
    (w:EV k×(ℝ×ℝ)→Vec (p+1))(x:Rows n (p+1))(a s h T W:ℝ),
    (n:ℝ)*h^2=1→0<h→(∀i,0 < inSample x i i)→(∀i,0<V₂ h x i i ∧ sqrt (V₂ h x i i)≤T)→
    spectralBounds (cubeParent x) κ K→|s|≤W→
    let center:=a-seenSymbol sectionTwoSymbol x a-phaseSymbol B flag x a
    center∈Icc η (1-η)→center+s*sixthPrice x∈Icc η (1-η)→
    seenSymbol (familySymbol c k4 g) x a= -seenSymbol sectionTwoSymbol x a-phaseSymbol B flag x a→
    w (loadedState F h a x)=qcalibratedWidth (scatterRadius (p+1)) (toScatter0 c) (toScatter4 k4) (toScatter33 g)
      (packedChart F (loadedState F h a x))→
    chartWidthAgreement F w h (h,a) (T*L*W) (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B flag) a s) x:=by
  obtain ⟨L,lp,crit⟩:=corr_critical p true ep eu kp Kp
  refine ⟨L,lp,?_⟩
  intro n k _ F B flag c k4 g w x a s h T W sc hp pos raw spec sw z za zs shift equal
  let A:=sampleFactor x
  have cv:A*A.transpose=Matrix.of (corrEntries (inSample x)):=factor_corr x kp spec
  have cg:A*A.transpose=correl (cubeParent x):=by rw [show correl (cubeParent x)=_ from normalized_cov x];exact cv
  have spA:spectrum (A*A.transpose) κ K:=by rw [cg];exact scatter_cov_spectrum _ spec
  have dg:∀i,(A*A.transpose) i i=1:=fit_diagonal x kp spec (standardizedFitted_std x pos)
  have q:scatterRadius (p+1) (inSample x,z)=factorRadius A z:=
    (scatter_smooth_gaussian p 1 (by decide) A _ pos cv kp Kp ep (ep.trans_le za.1) za.2 spA).2
  have off:=observed_symbol h x sc a c k4 g
  have cent:a+seenSymbol (familySymbol c k4 g) x a=z:=by rw [shift];dsimp only [z];ring
  rw [loaded_chart] at equal
  have orig(j):widthOnState F w h (h,a) (∑i,physicalLift F h (x i)) j=sqrt (V₂ h x j j)*factorRadius A z:=by
    have e:=congrFun equal j
    change _=sqrt (V₂ h x j j)*scatterRadius _ (qscatter (obsData h x),a+_) at e
    change w (loadedState F h a x) j=_
    rw [e,off,cent,qscatter_sample h x sc,q]
  let l:=z+s*sixthPrice x
  have diff:|factorRadius A l-factorRadius A z|≤L*abs s*sixthPrice x:=by
    have e:|factorRadius A l-factorRadius A z|≤L*|l-z|:=by
      simpa only [critical_absolute,add_zero] using (crit A A dg dg spA spA 0 (by norm_num) (by intros;simp) l zs z za).2
    have price:0≤sixthPrice x:=(sixthPrice_pos x).le
    simpa only [l,add_sub_cancel_left,abs_mul,abs_of_nonneg price,mul_assoc] using e
  refine ⟨fun i=>sqrt (V₂ h x i i)*factorRadius A l,physical_cube_rule F h hp x (fun j=>(raw j).1) _,?_⟩
  intro j;rw [orig,←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have m:=mul_le_mul (raw j).2 diff (abs_nonneg _) ((sqrt_nonneg _).trans (raw j).2)
  exact m.trans ((show |s|≤W from sw) |> fun u=>by
    have b:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u lp.le) ((sixthPrice_pos x).le)
    exact (mul_le_mul_of_nonneg_left b ((sqrt_nonneg _).trans (raw j).2)).trans_eq (by ring))
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_fitted_width_agreement
