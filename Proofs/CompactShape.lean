import MovingChart
open MeasureTheory Real Set Filter
open scoped NNReal ContDiff Topology
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

/-- Physical-coordinate implicit correction at h=δ sin s. Positive
parameters tending to zero correspond to a compact interval of s. Smooth
compactly supported thresholds give uniform bounds at every derivative
order of the correction on such intervals. -/
theorem compact_implicit {r:ℕ}(hr:1≤r)(g:E→E)(smooth:ContDiff ℝ r g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0≤δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃W:E×ℝ→E,ContDiff ℝ r W ∧
      (∀y s,W (y,s)=g (y+(δ*Real.sin s) • W (y,s))) ∧
      (∀x s,W (x-(δ*Real.sin s) • g x,s)=g x) ∧
      (∀y s,R+δ*M<‖y‖→W (y,s)=0) ∧
      ∀j:ℕ,j≤r → ∀D:ℝ,∃C:ℝ,∀y s,|s|≤D →
        ‖iteratedFDeriv ℝ j W (y,s)‖≤C:=by
  let G:=fun q:E×ℝ=>((δ*Real.sin q.2) • g q.1,(0:ℝ))
  have sl:LipschitzWith 1 Real.sin:=lipschitzWith_of_nnnorm_deriv_le Real.differentiable_sin
     (fun x=>by exact_mod_cast (show ‖deriv Real.sin x‖≤1 by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x))
  have Gs:ContDiff ℝ r G:=((contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).smul
     (smooth.comp contDiff_fst)).prodMk contDiff_const
  have Lg:LipschitzWith (1/2:ℝ≥0) G:=by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have hh:‖g x.1-g y.1‖≤(L:ℝ)*‖x-y‖:=(lipschitzWith_iff_norm_sub_le.mp lip _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) L.coe_nonneg)
    have sinle:|Real.sin x.2-Real.sin y.2|≤‖x-y‖:=by
      have v:=lipschitzWith_iff_norm_sub_le.mp sl x.2 y.2
      simp only [NNReal.coe_one,one_mul] at v
      exact v.trans (norm_snd_le (x-y))
    have first:‖(δ*Real.sin x.2) • (g x.1-g y.1)‖≤δ*((L:ℝ)*‖x-y‖):=by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg dp]
      apply mul_le_mul _ hh (norm_nonneg _) dp
      exact mul_le_of_le_one_right dp (Real.abs_sin_le_one _)
    have second:‖(δ*(Real.sin x.2-Real.sin y.2)) • g y.1‖≤δ*‖x-y‖*M:=by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg dp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left sinle dp) (bound _) (norm_nonneg _) (mul_nonneg dp (norm_nonneg _))
    have a:(δ*Real.sin x.2) • g x.1-(δ*Real.sin y.2) • g y.1=
       (δ*Real.sin x.2) • (g x.1-g y.1)+(δ*(Real.sin x.2-Real.sin y.2)) • g y.1:=by rw [smul_sub,mul_sub,sub_smul];abel
    change max ‖(δ*Real.sin x.2) • g x.1-(δ*Real.sin y.2) • g y.1‖ ‖(0:ℝ)-0‖≤_
    simp only [sub_self,norm_zero,max_eq_left (norm_nonneg _),NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [a];apply (norm_add_le ..).trans ((add_le_add first second).trans _)
    nlinarith only [mul_le_mul_of_nonneg_right sm (norm_nonneg (x-y))]
  obtain ⟨e,he,eC,_,_⟩:=inverse_of_half hr G Gs Lg
  let W:=fun q:E×ℝ=>g (e.symm q).1
  have wC:ContDiff ℝ r W:=smooth.comp eC.fst
  have inv(y:E)(t:ℝ):(e.symm (y,t)).1=y+(δ*Real.sin t) • W (y,t):=by
    have eqn:=he (e.symm (y,t))
    rw [e.apply_symm_apply] at eqn
    have same:=congrArg Prod.snd eqn
    change t=(e.symm (y,t)).2-0 at same
    simp only [sub_zero] at same
    have fst:=congrArg Prod.fst eqn
    change y=(e.symm (y,t)).1-(δ*Real.sin (e.symm (y,t)).2) • W (y,t) at fst
    rw [←same] at fst;exact sub_eq_iff_eq_add.mp fst.symm
  have fixed(y:E)(t:ℝ): W (y,t)=g (y+(δ*Real.sin t) • W (y,t)):=congrArg g (inv y t)
  have back(x:E)(t:ℝ):W (x-(δ*Real.sin t) • g x,t)=g x:=by
    have q:e (x,t)=(x-(δ*Real.sin t) • g x,t):=by rw [he];simp [G]
    change g (e.symm _).1=g x
    rw [←q,e.symm_apply_apply]
  have support(y:E)(t:ℝ)(big:R+δ*M<‖y‖):W (y,t)=0:=by
    have wb:=bound (e.symm (y,t)).1
    change ‖W (y,t)‖≤M at wb
    let v:=(δ*Real.sin t) • W (y,t)
    have vb:‖v‖≤δ*M:=by
      rw [show ‖v‖=δ*|Real.sin t| *‖W (y,t)‖ by simp [v,norm_smul,abs_mul,abs_of_nonneg dp]]
      exact mul_le_mul (mul_le_of_le_one_right dp (Real.abs_sin_le_one _)) wb (norm_nonneg _) dp
    have trig:=norm_sub_le (y+v) v
    rw [add_sub_cancel_right] at trig
    rw [fixed];exact cut _ (by linarith)
  refine ⟨W,wC,fixed,back,support,?_⟩
  intro j jr D
  have wl:Continuous (fun q:E×ℝ=>‖iteratedFDeriv ℝ j W q‖):=(wC.continuous_iteratedFDeriv (by exact_mod_cast jr)).norm
  let K:=Metric.closedBall (0:E×ℝ) (max (R+δ*M) D)
  obtain ⟨C,ub⟩:=(isCompact_closedBall (0:E×ℝ) (max (R+δ*M) D)).bddAbove_image wl.continuousOn
  refine ⟨max C 0,?_⟩
  intro y s hs
  by_cases bd:‖y‖≤R+δ*M
  · apply (ub ?_).trans (le_max_left _ _)
    refine ⟨(y,s),?_,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] using max_le_max bd hs
  · have hy:=lt_of_not_ge bd
    have opens:IsOpen {q:E×ℝ|R+δ*M<‖q.1‖}:=isOpen_lt continuous_const continuous_fst.norm
    have ev:W=ᶠ[𝓝 (y,s)](fun _=>0):=by
      filter_upwards [opens.mem_nhds hy] with q hq
      exact support q.1 q.2 hq
    have hder:=ev.filter_mono (nhdsWithin_le_nhds (s:=univ) (a:=(y,s)))
    have eqn:=hder.iteratedFDerivWithin_eq (𝕜:=ℝ) (ev.eq_of_nhds) j
    simpa only [iteratedFDerivWithin_univ,iteratedFDeriv_zero_fun,Pi.zero_apply] using
      (show ‖iteratedFDeriv ℝ j W (y,s)‖≤max C 0 by
        rw [show iteratedFDeriv ℝ j W (y,s)=0 by simpa only [iteratedFDerivWithin_univ,iteratedFDeriv_zero_fun,Pi.zero_apply] using eqn,norm_zero]
        exact le_max_right _ _)
end SelfNormalized.ShapeInverse
