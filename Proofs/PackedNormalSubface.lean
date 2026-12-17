import PackedNormalLaw
open MeasureTheory Real Set Finset Function
open scoped NNReal BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand
open CubeDensityChart BootstrapInterpolation EmpiricalReservoir ShapeInverse
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ]
variable [MeasurableSpace Θ][BorelSpace Θ]

private theorem side_offset (s:Fin 3)(u w:ℝ):
    sideInequality s (u-orientation s*(w-1)) 1 ↔ sideInequality s u w:=by
  by_cases z:s=0
  · simp [sideInequality,z]
  by_cases o:s=1
  · simp only [sideInequality,z,o,if_true,if_false,orientation,one_mul,show (1:Fin 3)≠0 by decide];constructor <;> intro h <;>linarith
  · simp only [sideInequality,z,o,if_false,orientation,neg_one_mul];constructor <;> intro h <;>linarith

private def fitMotion {p k}(F:Frame p k 4)(h:ℝ):(Vec p×EV k)→L[ℝ](EV k×Θ):=
   ((1/2:ℝ) • ((h • (lowPut F).comp (ContinuousLinearMap.fst ℝ _ _))+
     ((qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h).comp (highRest F)).comp (ContinuousLinearMap.snd ℝ _ _))).prod 0

private theorem fitMotion_norm {p k}(F:Frame p k 4)(h:ℝ)(hp:|h|≤1)(small:|h| *‖lowPut F‖≤1):
    ‖fitMotion (Θ:=Θ) F h‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one;intro q
  let D:=qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h
  change max ‖(1/2:ℝ) • (h • lowPut F q.1+D (highRest F q.2))‖ ‖(0:Θ)‖≤1*‖q‖
  rw [norm_zero,max_eq_left (norm_nonneg _),one_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have a:‖h • lowPut F q.1‖≤‖q‖:=by
    rw[norm_smul,Real.norm_eq_abs]
    calc _ ≤ |h| * (‖lowPut F‖*‖q.1‖):=mul_le_mul_of_nonneg_left ((lowPut F).le_opNorm _) (abs_nonneg _)
         _ ≤ ‖q.1‖:=by rw [←mul_assoc];exact mul_le_of_le_one_left (norm_nonneg _) small
         _ ≤ ‖q‖:=le_max_left ..
  have b:‖D (highRest F q.2)‖≤‖q‖:=by
    apply ((D.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (fit_norm F h hp))).trans
    exact (((highRest F).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (highRest_norm F))).trans (le_max_right ..)
  linarith only [norm_add_le (h • lowPut F q.1) (D (highRest F q.2)),a,b]

theorem packed_gaussian_signed_subface {p k}(F:Frame p k 4)(r:ℕ)(rp:1≤r){B l R:ℝ}(bp:0≤B)(lp:0<l)
    (s:Fin p→Fin 3)(w:EV k×Θ→Vec p)(wd:ContDiff ℝ (r+1:ℕ) w)
    (cut:∀x,R<‖x‖→∀j,w x j=1):
    ∃ε K:ℝ,0<ε ∧ 0≤K ∧ ∀(h:ℝ),|h|≤ε→∀(V H:Mat p),H*(V*V.transpose)=1→entriesNorm H≤B→
    (∀x:Vec p,l*‖x‖^2≤GaussianOrthant.bil H x x)→∀(m:ℕ)(z:ℝ),(m:ℝ)*z^2=1→
    ∀(v:EV k),lowGet F v=0→∀t:Θ,
    let A:=cubePiece (faceCoordinates F) (widthOnState F w h t) s
    ∀ma:MeasurableSet A,RegularApprox r 0 K ((step (projectedNormal F z V v))^[m] (indicatorTest A ma)):=by
  let G:=shiftedWidth F s w
  have cs:=shift_smooth F s w wd
  have ct:=shift_support F s w cut
  obtain ⟨L,M,δ,lg,mp,dp,gb,sm,cert⟩:=global_compact_shape r G cs R ct
  let B₀:Vec p→L[ℝ](EV k×Θ):=(lowPut F).prod 0
  let pr:(EV k×Θ)→L[ℝ]Vec p:=(lowGet F).comp (ContinuousLinearMap.fst ℝ _ _)
  have left(y):pr (B₀ y)=y:=lowGet_put F y
  let g:=fun x=>lowGet F (G x)
  have gd:ContDiff ℝ (r+1:ℕ) g:=(lowGet F).contDiff.comp cs
  have bb(x):B₀ (g x)=(G x,(0:Θ)):=by ext1;exact lowPut_displacement F s _;rfl
  have lips:LipschitzWith L (fun x=>B₀ (g x)):=by
    have e:(fun x=>B₀ (g x))=fun x=>(G x,(0:Θ)):=funext bb
    rw [e];exact (lg.prodMk (LipschitzWith.const 0)).weaken (by simp)
  have bound(x):‖B₀ (g x)‖≤M:=by rw [bb,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)];exact gb x
  have gv(x):‖g x‖≤M:=((lowGet F).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (get_norm F)).trans (gb x))
  have gc(x)(hx:R<‖x‖):g x=0:=by change lowGet F (shiftedWidth F s w x)=0;rw [ct x hx,map_zero]
  obtain ⟨K,applyP⟩:=gaussian_injected_probability (S:=EV k) p r rp bp lp B₀ pr left g gd L lips M R δ mp dp bound M mp gv gc sm
  let e:=min δ (min 1 (1+‖lowPut F‖)⁻¹)
  have ep:0<e:=lt_min dp (lt_min zero_lt_one (inv_pos.mpr (by positivity)))
  refine ⟨e,max K 0,ep,le_max_right ..,?_⟩
  intro h he V H iv bH lo m z mz v nv t A ma
  have h1:|h|≤1:=he.trans ((min_le_right ..).trans (min_le_left ..))
  have hd:|h/2|≤δ:=by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [he.trans (min_le_left δ _),abs_nonneg h]
  have cap:|h| *‖lowPut F‖≤1:=by
    have q:=he.trans ((min_le_right ..).trans (min_le_right ..))
    have d:0<1+‖lowPut F‖:=by positivity
    have a:= (le_div_iff₀ d).mp (by simpa only [one_div] using q : |h|≤1/(1+‖lowPut F‖))
    nlinarith only [a,abs_nonneg h]
  let D:=qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h
  let motion:=fitMotion (Θ:=Θ) F h
  have axis(y:Vec p):motion (y,0)=(h/2) • B₀ y:=by
    ext1
    · change (1/2:ℝ) • (h • lowPut F y+D (highRest F (0:EV k)))=(h/2) • lowPut F y
      rw [map_zero,map_zero,add_zero,smul_smul];congr 1;ring
    · simp [motion,fitMotion,B₀]
  let u:=cubePiece (fun y:Vec p=>y) (fun _ _=>1) s
  have um:MeasurableSet u:=piece_measurable _ _ measurable_id measurable_const s
  let a:=((1/2:ℝ) • D (m • v),t)
  obtain ⟨_,reg,jets⟩:=applyP V H iv bH lo u um (h/2) hd a (lowGet F) (get_norm F) motion (fitMotion_norm F h h1 cap) axis
  let f:Test (EV k):=(step (projectedNormal F z V v))^[m] (indicatorTest A ma)
  have value:f.value=fun x=>(ProjectedSandwich.factorLaw V).real ((fun y=>(y+lowGet F x)-g (a+motion (y+lowGet F x,x))) ⁻¹' u):=by
    funext x
    change ((step (projectedNormal F z V v))^[m] (indicatorTest A ma)).value x=_
    rw [packed_normal_exact F m z mz V v A ma]
    congr 1;ext y
    let q:=x+(lowPut F y+m • v)
    have first:lowGet F q=y+lowGet F x:=by simp [q,map_add,lowGet_put,nv,add_comm]
    have dc:D (lowPut F (lowGet F x))+D (highRest F x)=D x:=by rw [←map_add,split_packed]
    rw [show D (lowPut F (lowGet F x))=h • lowPut F (lowGet F x) from fitPut F h _] at dc
    have location:a+motion (y+lowGet F x,x)=((1/2:ℝ) • D q,t):=by
      ext1
      · change (1/2:ℝ) • D (m • v)+(1/2:ℝ) • (h • lowPut F (y+lowGet F x)+D (highRest F x))=(1/2:ℝ) • D q
        simp only [q,map_add,smul_add,←add_assoc,show D (lowPut F y)=h • lowPut F y from fitPut F h _]
        rw [←dc];module
      · change t+0=t;rw [add_zero]
    change (∀j,sideInequality (s j) (faceCoordinates F q j) (widthOnState F w h t q j)) ↔
      ∀j,sideInequality (s j) ((y+lowGet F x-g (a+motion (y+lowGet F x,x))) j) 1
    rw [location,←first];apply forall_congr';intro j
    have e:g ((1/2:ℝ) • D q,t) j=orientation (s j)*(widthOnState F w h t q j-1):=by
      change packedDisplacement F s (w ((2:ℝ) • ((1/2:ℝ) • D q),t)) (packedLin F j)=_
      rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,displacement_eq];rfl
    change _ ↔ sideInequality (s j) ((lowGet F q) j-g ((1/2:ℝ) • D q,t) j) 1
    rw [e];exact (side_offset (s j) _ _).symm
  apply exact_regular_approx (s:=f)
  · rwa [value]
  · rw [value];intro x i ir;exact (jets x i ir).trans (le_max_left ..)
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.packed_gaussian_signed_subface
