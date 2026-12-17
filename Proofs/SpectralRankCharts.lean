import PopulationRawRankSymbol
import TensorCoefficientRank
import MarginScales
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification EmpiricalGaussian CubeDensityChart EmpiricalCube CubeTensorMoments
open EmpiricalPrice (spectralClass spectralClass_compact gram_factorOf ps_of_spectrum)
theorem std_spectral_levels {p:ℕ}[NeZero p](P:RowLaw p){κ K η:ℝ}(kp:0<κ)(ep:0<η)(std:standardRows P)
    (sp:spectralBounds P κ K):∀a∈Icc (η/2) (1-η/2),(correl P,a)∈spectralClass p κ K (η/2) 1:=by
  let A:=canonicalFactor P;let R:=Matrix.of (correl P)
  have sym:R.transpose=R:=by ext i j;exact integral_congr_ae (ae_of_all _ (fun z:Vec p=>mul_comm (z j) (z i)))
  have se:spectrum R κ K:=by intro x;simpa only [GaussianOrthant.bil,mul_assoc] using sp x
  have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sym kp.le se)
  have diag(i):(A*A.transpose) i i=1:=by rw [fac];exact (std i).2
  have rows(i j):|correl P i j|≤1:=by have b:=(gram_bounds A diag).2.1 i j;rw [fac] at b;exact b
  have bound:‖correl P‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (rows i)
  intro a ac
  refine ⟨max_le bound ?_,ac,(fun i j=>congrFun (congrFun sym j) i),fun i=>(std i).2,se⟩
  change |a|≤1
  exact abs_le.mpr ⟨by linarith only [ac.1,ep],by linarith only [ac.2,ep]⟩

theorem level_uniform_on_compact {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E](K:Set (E×ℝ))(kc:IsCompact K)
    (f:E×ℝ→ℝ)(reg:∀s∈K,ContDiffAt ℝ 2 f s):
    ∃H:ℝ,0<H ∧ ∀(S:E)(η:ℝ),(∀t∈Icc (η/2) (1-η/2),(S,t)∈K)→LevelJetBound (fun t=>f (S,t)) η H:=by
  obtain ⟨U,ub⟩:=kc.exists_bound_of_continuousOn (f:=f) (fun s hs=>(reg _ hs).continuousAt.continuousWithinAt)
  obtain ⟨V,vb⟩:=kc.exists_bound_of_continuousOn (f:=fderiv ℝ f) (fun s hs=>((reg _ hs).fderiv_right (m:=1) (by decide)).continuousAt.continuousWithinAt)
  let H:=1+|U|+|V|
  have u:U≤H:=by dsimp [H];linarith only [le_abs_self U,abs_nonneg V]
  have v:V≤H:=by dsimp [H];linarith only [le_abs_self V,abs_nonneg U]
  refine ⟨H,by dsimp [H];positivity,?_⟩
  intro S η line
  have d(t)(ht:t∈Icc (η/2) (1-η/2)):HasDerivAt (fun a=>f (S,a)) ((fderiv ℝ f (S,t)) ((0:E),1)) t:=
    ((reg _ (line t ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t S).prodMk (hasDerivAt_id t))
  refine ⟨fun t ht=>(ub _ (line t ht)).trans u,fun t ht=>(d t ht).differentiableAt,?_⟩
  intro t ht;rw [(d t ht).deriv]
  have e:=ContinuousLinearMap.le_opNorm (fderiv ℝ f (S,t)) ((0:E),(1:ℝ))
  have hn : ‖((0:E),(1:ℝ))‖=1:=by rw [Prod.norm_def];simp
  rw [hn,mul_one] at e
  exact e.trans ((vb _ (line t ht)).trans v)

theorem family_scaled_chart {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(ep:0<η)(c:Family0 p)(k:Family4 p)(g:Family33 p)
    (reg:∀s∈spectralClass p κ K (η/2) 1,
      ContDiffAt ℝ 2 c s ∧ (∀i,ContDiffAt ℝ 2 (fun z=>k z i) s) ∧ (∀i j,ContDiffAt ℝ 2 (fun z=>g z i j) s)):
    ∃C:ℝ,0<C ∧ ∀(P:RowLaw p){M:ℝ},0≤M→standardRows P→spectralBounds P κ K→momentBound P 6 M→
    ∀(n:ℕ)[NeZero n],ScaledRankChart (fun a=>familySymbol c k g P a/(n:ℝ)) η (C*sqrt (ratePrice n M)):=by
  let S:=spectralClass p κ K (η/2) 1;have ks:IsCompact S:=spectralClass_compact ..
  obtain ⟨u,up,cu⟩:=level_uniform_on_compact S ks c (fun z hz=>(reg z hz).1)
  choose v vp cv using fun i=>level_uniform_on_compact S ks (fun z=>k z i) (fun z hz=>(reg z hz).2.1 i)
  choose w wp cw using fun i j=>level_uniform_on_compact S ks (fun z=>g z i j) (fun z hz=>(reg z hz).2.2 i j)
  let H:=u+(∑i,v i)+(∑i,∑j,w i j)
  have v0:0≤∑i,v i:=sum_nonneg (fun i _=>(vp i).le)
  have w0(i):0≤∑j,w i j:=sum_nonneg (fun j _=>(wp i j).le)
  have wt:0≤∑i,∑j,w i j:=sum_nonneg (fun i _=>w0 i)
  have h0:0<H:=by dsimp [H];linarith
  have vu(i):v i≤H:=by have s:=single_le_sum (fun j _=>(vp j).le) (mem_univ i); dsimp [H];linarith
  have wu(i j):w i j≤H:=by
    have a:=single_le_sum (fun j' _=>(wp i j').le) (mem_univ j);have b:=single_le_sum (fun i' _=>w0 i') (mem_univ i)
    dsimp [H];linarith
  let C:=1+tensorRankConstant p H
  have c0:0<C:=by dsimp [C,tensorRankConstant];positivity
  refine ⟨C,c0,?_⟩
  intro P M mp std sp mom n _
  have line:=std_spectral_levels P kp ep std sp
  have mono {a b:ℝ}{f:ℝ→ℝ}(jt:LevelJetBound f η a)(ab:a≤b):LevelJetBound f η b:=
    ⟨fun t ht=>(jt.values t ht).trans ab,jt.diff,fun t ht=>(jt.derivs t ht).trans ab⟩
  have out:=tensor_coefficient_rank (n:=n) P mp h0.le std mom (fun a=>c (correl P,a)) (fun a=>k (correl P,a)) (fun a=>g (correl P,a))
    (mono (cu _ _ line) (by dsimp [H];linarith)) (fun i=>mono (cv i _ _ line) (vu i)) (fun i j=>mono (cw i j _ _ line) (wu i j))
  exact out.enlarge (mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (sqrt_nonneg _))

theorem raw_family_scaled_chart {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    ∃C:ℝ,0<C ∧ ∀(P:RowLaw p){M:ℝ},0≤M→standardRows P→spectralBounds P κ K→momentBound P 6 M→
    ∀(n:ℕ)[NeZero n],ScaledRankChart (fun a=>sectionTwoSymbol P a/(n:ℝ)) η (C*sqrt (ratePrice n M)):=by
  obtain ⟨C,cp,cc⟩:=family_scaled_chart kp ep (rawFamily0 p) (rawFamily4 p) (rawFamily33 p) (fun z hz=>spectral_raw_symbol kp Kp (half_pos ep) hz 2)
  refine ⟨C,cp,?_⟩;intro P M mp std sp mom n _
  have near:=cc P mp std sp mom n
  let I:=Icc (η/2) (1-η/2)
  have eq (a)(ac:a∈I): sectionTwoSymbol P a=familySymbol (rawFamily0 p) (rawFamily4 p) (rawFamily33 p) P a:=
    canonical_section_two_symbol P kp Kp (half_pos ep) ac std sp (Manuscript.marginalMomentLower P (by norm_num) (by norm_num: (4:ℝ)≤6) mom)
  refine ⟨fun t ht=>by rw [eq _ ht];exact near.size _ ht,fun s hs t ht=>by rw [eq _ hs,eq _ ht];exact near.variation _ hs _ ht,?_⟩
  exact near.smooth.congr (fun t ht=>by rw [eq _ ht])

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.raw_family_scaled_chart
