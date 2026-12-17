import UniformFittedFaceClass
import FiniteGeneratorBerry
import OrdinaryFitInterfaces
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalThird ProjectedSandwich EmpiricalCalibration EmpiricalTwoBands EmpiricalGaussian EmpiricalMoments EmpiricalRankEvents
/-- Uniform quantitative comparison for the conditional fitted face row,
with the exact same full-sample standardized parent and a linear random
third-moment price. All cutoffs below act only in the proof. -/
theorem fitted_face_berry (p:ℕ)[NeZero p]{κ Λ κ₀ K B:ℝ}
    (kp:0<κ)(Lp:0<Λ)(k0:0<κ₀)(K1:1≤K)(bp:0≤B):
    ∃V:ℝ,0<V ∧ ∀(n:ℕ)[NeZero n](x:Rows n p),
      let d:=varianceScale x
      let P:=standardizedFitted x d
      let h:=(sqrt (n:ℝ))⁻¹
      covarianceCore K κ₀ x→‖fittedMean x‖≤1→(∀j,1/2≤d j ∧ d j≤2)→
      standardRows P→spectralBounds P κ Λ→
      ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→∀L:Fin p→Fin p→Fin p→ℝ,
      (∀j i k,|L j i k|≤B)→∀t:Vec p,
      |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {z|∀j,h*(∑i,faceRow P L h (z i) j)≤t j}-
        cdf (factorLaw A) t|≤V*(h*conditionalBudget x):=by
  let W:=2*(K+1);let F:=sqrt p*((p:ℝ)^2*B*(1+W^2))
  let R:=1+2*(sqrt p*(2*K))+2*F
  have kk:0<K:=by linarith
  have wp:0<W:=by dsimp only [W];positivity
  have fp:0≤F:=by dsimp only [F];positivity
  have Rp:0<R:=by dsimp only [R];positivity
  obtain ⟨H,r,Hp,rp,cls⟩:=linear_face_class p (Λ:=Λ) kp bp
  let j0:=(κ₀*(1/2)^2)/8
  have jp:0<j0:=by dsimp only [j0];positivity
  obtain ⟨D,Dp,be⟩:=finite_generated_orthant_berry p (Λ:=Λ+κ/2) (half_pos kp) Rp jp
  obtain ⟨G,Gp,gauss⟩:=gaussian_face_rate p kp Lp bp
  let τ:=min r (min (1/W) (κ₀/(1+128*F^2)))
  have tp:0<τ:=lt_min rp (lt_min (one_div_pos.mpr wp) (div_pos k0 (by positivity)))
  let V:=max (1/τ) (D*(1+H)+G)
  have vp:0<V:=(one_div_pos.mpr tp).trans_le (le_max_left _ _)
  refine ⟨V,vp,?_⟩
  intro n _ x d P h core avg bds std spec A fac L bd t
  let μ:Measure (Vec p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  haveI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>μ)):=Measure.pi.instIsProbabilityMeasure _
  let U:=fun i=>units d (centered x i)
  let Y:=faceRow P L h
  let b:=fun j=>∫x,Y x j ∂μ
  let Q:=centeredLaw μ Y (faceRow_meas P L h) b
  let M:=64*((n:ℝ)⁻¹*∑i,‖x i‖^3)
  let J:=1+(p:ℝ)*M
  have mp:0≤M:=by dsimp [M];positivity
  have j1:1≤J:=by dsimp only [J];linarith only [mul_nonneg (Nat.cast_nonneg p) mp]
  have idJ:conditionalBudget x=J:=by dsimp [conditionalBudget,J,M];ring
  rw [idJ]
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h1:h≤1:=(inv_le_one₀ (sqrt_pos.mpr np)).2 (by simpa using Real.sqrt_le_sqrt (by exact_mod_cast NeZero.one_le: (1:ℝ)≤n))
  have hs:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have du(i):|d i|≤2:=by rw [abs_of_nonneg (by linarith only [(bds i).1])];exact (bds i).2
  have dl(i):(1/2:ℝ)≤|d i|:=(bds i).1.trans (le_abs_self _)
  have mom:momentBound P 3 M:=by have v:=standardFitted_moment x d (by norm_num:0≤(2:ℝ)) du;norm_num at v;exact v
  by_cases small:h*J≤τ
  · have hm:h≤τ:=(le_mul_of_one_le_right hp.le j1).trans small
    have hm1:h≤1/W:=hm.trans ((min_le_right ..).trans (min_le_left ..))
    have hw:h*W≤1:=(le_div_iff₀ wp).mp hm1
    have hm2:h≤κ₀/(1+128*F^2):=hm.trans ((min_le_right ..).trans (min_le_right ..))
    have ds:32*(h*F)^2≤κ₀*(1/2)^2:=by
      have a: h*(1+128*F^2)≤κ₀:=(le_div_iff₀ (by positivity)).mp hm2
      have q:h^2≤h:=by nlinarith only [mul_le_mul_of_nonneg_right h1 hp.le]
      have w':(h*F)^2≤h*F^2:=by rw [mul_pow];exact mul_le_mul_of_nonneg_right q (sq_nonneg _)
      nlinarith only [hp.le,a,w']
    obtain ⟨c,coreY⟩:=fitted_face x d k0 kk.le (by norm_num:0<(1/2:ℝ)) (by norm_num:0≤(2:ℝ)) dl du avg core std hp bp hw L bd ds
    have ym:Measurable Y:=faceRow_meas P L h
    have rm:Measurable (fun i=>Y (U i)-b):=measurable_of_finite _
    have gen:(indexLaw n).map (fun i=>Y (U i)-b)=(Q:Measure (Vec p)):=by
      change _=((indexLaw n).map U).map (fun v=>Y v-b)
      rw [Measure.map_map (ym.sub_const b) (measurable_of_finite _)];rfl
    have cbase:ScoreCore (indexLaw n) (fun i=>toEucl (Y (U i))) (1/2) R j0:=by
      refine ⟨keptIndices K x,(Set.toFinite _).measurableSet,core.1,c,?_⟩
      apply core_mono coreY _ le_rfl
      change 2*(sqrt p*(2*K))+2*(h*F)≤R
      dsimp only [R];nlinarith only [mul_le_mul_of_nonneg_right h1 fp]
    have cr:ScoreCore (indexLaw n) (fun i=>toEucl (Y (U i)-b)) (1/2) R j0:=score_translate _ _ (toEucl b) cbase
    obtain ⟨mean,momQ,qc,specQ⟩:=cls P mp std mom spec L bd hp h1 (small.trans (min_le_left ..))
    obtain ⟨Dmat,dmat⟩:=population_factor Q (half_pos kp).le specQ
    let u:=fun j=>t j-n*h*b j
    have e:=be n (fun i=>Y (U i)-b) Q gen cr mean (H*J) (mul_nonneg Hp.le (by linarith)) momQ specQ Dmat dmat n NeZero.one_le hp hs u
    have g:=gauss n h hp h1 hs P std mom A fac (by rw [fac];exact scatter_cov_spectrum P spec) L bd Dmat
      (fun i j=>(congrFun (congrFun dmat i) j).trans (qc i j)) t
    rw [centered_sum_event μ Y ym b n h t]
    apply (abs_sub_le _ (cdf (factorLaw Dmat) u) _).trans ((add_le_add e g).trans ?_)
    have num:D*(1+H*J)*h+G*(h*J)≤(D*(1+H)+G)*(h*J):=by nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j1 Dp) hp.le]
    exact num.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg hp.le (by linarith)))
  · have v:((1:ℝ)/τ)*τ=1:=by field_simp
    have le:1≤V*(h*J):=by
      rw [←v];apply mul_le_mul (le_max_left ..) (le_of_not_ge small) tp.le vp.le
    have q:0≤(Measure.pi (fun _:Fin n=>μ)).real {z|∀j,h*(∑i,Y (z i) j)≤t j} ∧
      (Measure.pi (fun _:Fin n=>μ)).real {z|∀j,h*(∑i,Y (z i) j)≤t j}≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
    have s:0≤cdf (factorLaw A) t ∧ cdf (factorLaw A) t≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
    exact (abs_le.mpr ⟨by linarith only [q.1,s.2],by linarith only [q.2,s.1]⟩).trans le
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fitted_face_berry
