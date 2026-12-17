import GaussianPackedChart
open MeasureTheory Real Set Finset Function Metric
open scoped NNReal BigOperators ContDiff
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification ProjectedSandwich ShapeInverse CubeDensityChart EmpiricalGaussian BootstrapInterpolation
variable {Θ S:Type}
  [NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
  [NormedAddCommGroup S][NormedSpace ℝ S]
theorem gaussian_injected_probability (p r:ℕ)(rp:1≤r){B l:ℝ}(bp:0≤B)(lp:0<l)
    (B₀:Vec p→L[ℝ]Θ)(pr:Θ→L[ℝ]Vec p)(left:∀x,pr (B₀ x)=x)(g:Θ→Vec p)(gs:ContDiff ℝ (r+1:ℕ) g)
    (L:ℝ≥0)(gl:LipschitzWith L (fun x=>B₀ (g x)))(M R δ:ℝ)(mp:0≤M)(dp:0<δ)
    (gb:∀x,‖B₀ (g x)‖≤M)(V₀:ℝ)(vp:0≤V₀)(disp:∀x,‖g x‖≤V₀)(gc:∀x,R<‖x‖→g x=0)(small:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ,∀(V H:Mat p),H*(V*V.transpose)=1→entriesNorm H≤B→
      (∀x:Vec p,l*‖x‖^2≤GaussianOrthant.bil H x x)→
      ∀(U:Set (Vec p)),MeasurableSet U→∀(h:ℝ),|h|≤δ→∀(a:Θ)(T:S→L[ℝ]Vec p),‖T‖≤1→
      ∀(F:(Vec p×S)→L[ℝ]Θ),‖F‖≤1→(∀z,F (z,0)=h • B₀ z)→
      let prob:=fun s=>(factorLaw V).real ((fun y=>(y+T s)-g (a+F (y+T s,s))) ⁻¹' U)
      (∀s,0≤prob s ∧ prob s≤1) ∧ ContDiff ℝ r prob ∧ ∀s (j:ℕ),j≤r→‖iteratedFDeriv ℝ j prob s‖≤K:=by
  let k:=p+1
  have kd:Module.finrank ℝ (Vec p)<k:=by simp [Vec,k]
  obtain ⟨J,jp,jets⟩:=gaussian_shape_jet p r k bp lp
  let normC:=fun H:Entries p =>sqrt (Matrix.det H)/standardMass p
  have cn:Continuous normC:= by
    dsimp only [normC]
    apply Continuous.div_const
    exact (Continuous.matrix_det (continuous_id : Continuous (fun H:Entries p=>H))).sqrt
  obtain ⟨D,db⟩:=(isCompact_closedBall (0:Entries p) B).exists_bound_of_continuousOn cn.continuousOn
  obtain ⟨W,N,Np,charts⟩:=gaussian_injected_chart (S:=S) (by omega:1≤r+1) B₀ pr left g gs L gl M R δ mp dp gb V₀ disp gc small
  obtain ⟨K,im⟩:=uniform_image_probability (S:=S) (volume:Measure (Vec p)) r k rp kd V₀ (|D| *J) N vp (by positivity) Np
  refine ⟨K,?_⟩
  intro V H inv hb bound U um h hh a T tp F fp fx prob
  let d:=gaussianKernel H 0
  have hs:ContDiff ℝ r (CubeDensityChart.shape H):=by
    unfold CubeDensityChart.shape GaussianOrthant.bil
    apply ContDiff.exp;apply ContDiff.div_const;apply ContDiff.neg
    apply ContDiff.sum;intro i _;apply ContDiff.sum;intro j _
    exact (contDiff_apply ℝ ℝ i).mul (contDiff_const.mul (contDiff_apply ℝ ℝ j))
  have de:d=fun x:Vec p=>normC H • CubeDensityChart.shape H x:=by funext x;simp [d,normC,gaussianKernel,smul_eq_mul]
  have dn:0≤normC H:=div_nonneg (sqrt_nonneg _) (integral_nonneg (fun _=> (exp_pos _).le))
  have gd:ContDiff ℝ r d:=by rw [de];exact contDiff_const.smul hs
  have dpos(x):0≤d x:=by rw[de];exact mul_nonneg dn (exp_pos _).le
  have mass:(∫x,d x)=1:=by
    have a:=factor_kernel_integral V H inv Set.univ MeasurableSet.univ
    simpa only [measureReal_univ_eq_one,setIntegral_univ,d] using a.symm
  have ig:Integrable d:=by
    by_cases hi:Integrable d
    · exact hi
    · have z:=integral_undef hi
      linarith only [z,mass]
  have bC:=db H (mem_closedBall_zero_iff.mpr hb)
  have dj:(∀z (i:ℕ),i≤r→‖iteratedFDeriv ℝ i d z‖≤(|D| *J)*decay k z):=by
    intro z i ir
    rw [de,iteratedFDeriv_const_smul_apply' ((hs.of_le (by exact_mod_cast ir)).contDiffAt)]
    apply (ContinuousMultilinearMap.opNorm_smul_le (normC H) (iteratedFDeriv ℝ i (CubeDensityChart.shape H) z)).trans
    rw [mul_assoc]
    exact mul_le_mul (bC.trans (le_abs_self D)) (jets H hb bound z i ir) (norm_nonneg _) (abs_nonneg _)
  let Φ:=fun q:Vec p×S=>(q.1-T q.2)+W h (a+F q)
  obtain ⟨fd,inj,nz,img,dis,jet⟩:=(charts h hh).2 a T tp F fp fx
  have out:=im U um d gd dpos ig mass.le dj Φ fd jet (fun s=>(inj s).injOn) nz T (T.lipschitz.weaken (by exact_mod_cast tp)) dis
  have eq:prob=fun s=>∫z in (fun y=>Φ (y,s)) '' U,d z:=by
    funext s
    have me:=um.image_of_continuousOn_injOn ((fd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) (inj s).injOn
    dsimp only [prob];rw [←img s U];exact factor_kernel_integral _ _ inv _ me
  rw [eq];exact out

end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.gaussian_injected_probability
