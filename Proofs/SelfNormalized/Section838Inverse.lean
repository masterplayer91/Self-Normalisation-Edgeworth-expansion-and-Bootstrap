import SelfNormalized.Section838Winner
import SelfNormalized.Section838Curve
noncomputable section
set_option maxHeartbeats 4000000
-- Adapted from OrdinaryWildThreeHalves, lines 13098–13212, with the attained cut.
section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace WildWinnerShift
open OrdinaryWildThreeHalves WildCountSupport.PopulationAssembly

/-- Lower central endpoints gain a square root of the logarithm of dimension,
also when the maximum has negative central quantiles in small dimension. -/
theorem central_dimension_factor {p:ℕ} [NeZero p] {A t:ℝ} (Ap:0<A)
    (tail:(p:ℝ)*normalTail t≤A):
    sqrt (1+log (p:ℝ))≤sqrt (2+|log (A/normalTailConstant)|)*(1+max 0 t):=by
  let u:=max 0 t
  let c:=normalTailConstant
  have cp:0<c:=normalTailConstant_pos
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have up:0≤u:=le_max_left _ _
  have op:0<1+u:=by linarith
  have a:=normal_tail_lower up
  have m:normalTail u≤normalTail t:=measureReal_mono (Ioi_subset_Ioi (le_max_right _ _))
  have z:= (mul_le_mul_of_nonneg_left (a.trans m) pp.le).trans tail
  have low:(p:ℝ)≤(A/c)*(1+u)*exp (u^2/2):=by
    have zz:=mul_le_mul_of_nonneg_right z op.le
    change (p:ℝ)*(c*exp (-u^2/2)/(1+u))*(1+u)≤A*(1+u) at zz
    rw [mul_assoc,div_mul_cancel₀ _ op.ne'] at zz
    have exid:exp (-u^2/2)*exp (u^2/2)=1:=by rw [←exp_add];convert exp_zero using 2;ring
    have feas:=mul_le_mul_of_nonneg_right zz (exp_pos (u^2/2)).le
    have simpL:(p:ℝ)*(c*exp (-u^2/2))*exp (u^2/2)=p*c:=by rw [mul_assoc, mul_assoc,exid,mul_one]
    rw [simpL] at feas
    apply (le_div_iff₀ cp).mpr feas |>.trans_eq
    ring
  have w:=Real.log_le_log pp low
  rw [Real.log_mul (mul_pos (div_pos Ap cp) op).ne' (exp_pos _).ne',
    Real.log_mul (div_pos Ap cp).ne' op.ne',Real.log_exp] at w
  have ll:=Real.log_le_sub_one_of_pos op
  have hh:=le_abs_self (log (A/c))
  have hcc:0≤|log (A/c)|:=abs_nonneg _
  have aux:1+log (p:ℝ)≤(2+|log (A/c)|)*(1+u)^2:=by
    nlinarith only [w,ll,hh,hcc,up,sq_nonneg u,mul_nonneg hcc up,mul_nonneg hcc (sq_nonneg u)]
  apply (sqrt_le_sqrt aux).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq op.le]

/-- Under uniform marginal standardization and a spectral upper bound, the
inverse CDF is uniformly Lipschitz on any central level interval with the
dimension-improving scale 1/sqrt(log(ep)). The constant depends only on the
centrality level and the spectral upper bound. -/
theorem gaussian_inverse_central {K η:ℝ} (Kp:0<K) (ep:0<η) (eu:η<1/2):
    ∃ C:ℝ,0<C ∧ ∀ (p:ℕ) [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ) {M κ:ℝ} (_data:dataClass P M κ K)
      (_fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
      {s t:ℝ}, s≤t → η≤gaussianMaxCDF A s → gaussianMaxCDF A t≤1-η →
      sqrt (1+log (p:ℝ))*(t-s)≤C*(gaussianMaxCDF A t-gaussianMaxCDF A s):=by
  let e:=η/2
  have e0:0<e:=by dsimp [e];linarith
  have e1:e<1:=by dsimp [e];linarith
  have te:=tendsto_cdf_atBot (gaussianReal 0 1)
  obtain ⟨b,hb⟩:=(te.eventually (eventually_lt_nhds e0)).exists
  let L:=exp (((2:ℝ)^K-1)*(-log e))
  let H:=2*L/η
  let B:=|b|
  let W:=H+(1+B)*(H+2*B+1)
  let N:=sqrt (2+|log (L/normalTailConstant)|)
  have Lp:0<L:=exp_pos _
  have Hp:0<H:=by dsimp only [H];positivity
  have Bn:0≤B:=abs_nonneg _
  have Wp:0<W:=by dsimp only [W];positivity
  have Np:0<N:=Real.sqrt_pos.mpr (by positivity)
  refine ⟨N*(W*exp W/e),by positivity,?_⟩
  intro p _ P A M κ data fac s t st sl tu
  let F:=gaussianMaxCDF A
  obtain ⟨q,fq⟩:=Calibration.Endpoints.Response.has_cut data fac e0 e1
  change F q=e at fq
  have qs:q≤s:=by
    by_contra! bad
    have le : F s≤F q:=maxcdf_monotone A bad.le
    have le' : η≤F s:=sl
    dsimp only [e] at fq
    linarith only [fq,le,le',ep]
  have qt:=qs.trans st
  have diag(j):(∑i,A j i*A j i)=1:=(fac j j).trans ((gaussian_class_from_data P data).1 j).2
  have qlo:-B≤q:=by
    have one: e≤(gaussianReal 0 1).real (Iic q):=fq.symm.le.trans (gaussian_max_marginal_tail A diag q).1
    have c:(gaussianReal 0 1).real (Iic b)<e:=by simpa only [cdf_eq_real] using hb
    have qb:b≤q:=le_of_not_ge (fun h=>not_le_of_gt c (one.trans (measureReal_mono (Iic_subset_Iic.mpr h))))
    exact (neg_abs_le b).trans qb
  have tailq:(p:ℝ)*normalTail q≤L:=central_gaussian_tail_budget P A data fac Kp e0 fq.ge
  have tailt:η≤(p:ℝ)*normalTail t:=(by linarith only [tu]:η≤1-F t).trans (gaussian_max_marginal_tail A diag t).2
  let delta:=(t^2-q^2)/2
  have mult:exp delta*((p:ℝ)*normalTail t)≤(p:ℝ)*normalTail q:=by
    have g:=mul_le_mul_of_nonneg_left (tail_ratio_squared qt) (Nat.cast_nonneg p)
    dsimp only [delta];convert g using 1;ring
  have ratio:=((mul_le_mul_of_nonneg_left tailt (exp_nonneg delta)).trans mult).trans tailq
  have diff:t^2-q^2≤H:=by
    have d:=Real.add_one_le_exp delta
    have r:exp delta≤L/η:=(le_div_iff₀ ep).mpr ratio
    dsimp only [delta] at d r
    dsimp only [H];rw [mul_div_assoc];linarith only [d,r]
  have w:=square_gap_window qt qlo Bn Hp.le diff
  change (t-q)*(1+max 0 t)≤W at w
  have tw:(t-q)*max 0 t≤W:=by linarith only [w,mul_add (t-q) 1 (max 0 t),mul_one (t-q),qt]
  have expcap:=exp_le_exp.mpr tw
  have fns:0≤F t-F s:=sub_nonneg.mpr (maxcdf_monotone A st)
  have bound:=gaussian_secant_lower A diag qs st
  have num:=mul_le_mul_of_nonneg_left bound (show 0≤1+max 0 t by positivity)
  have scale:(1+max 0 t)*(t-s)*e≤(W*exp W)*(F t-F s):=by
    have ds:e≤F s-F q:=by rw [fq];dsimp only [e];linarith only [sl]
    have lhs:=mul_le_mul_of_nonneg_left ds (mul_nonneg (by positivity:0≤1+max 0 t) (sub_nonneg.mpr st))
    have rhs:=mul_le_mul_of_nonneg_right (mul_le_mul w expcap (exp_pos _).le Wp.le) fns
    dsimp only [F] at *
    linarith only [lhs,num,rhs,show (1+max 0 t)*((t-s)*(gaussianMaxCDF A s-gaussianMaxCDF A q))=(1+max 0 t)*(t-s)*(gaussianMaxCDF A s-gaussianMaxCDF A q) by ring,show (1+max 0 t)*((t-q)*exp ((t-q)*max 0 t)*(gaussianMaxCDF A t-gaussianMaxCDF A s))=(t-q)*(1+max 0 t)*exp ((t-q)*max 0 t)*(gaussianMaxCDF A t-gaussianMaxCDF A s) by ring]
  have rt: (p:ℝ)*normalTail t≤L:=by
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=gaussianReal 0 1) (Ioi_subset_Ioi qt)) (Nat.cast_nonneg p)).trans tailq
  have root:=central_dimension_factor Lp rt
  have slope: (1+max 0 t)*(t-s)≤(W*exp W/e)*(F t-F s):= by
    apply ((le_div_iff₀ e0).mpr scale).trans_eq;ring
  calc _ ≤ (N*(1+max 0 t))*(t-s):=mul_le_mul_of_nonneg_right root (sub_nonneg.mpr st)
       _ = N*((1+max 0 t)*(t-s)):=by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left slope Np.le).trans_eq (by ring)
end WildWinnerShift
end
end
