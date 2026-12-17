import UniformShape
import UniformImage
open MeasureTheory ProbabilityTheory Real Set Finset Function
open scoped ContDiff NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][ProperSpace E]
variable {S:Type*}[NormedAddCommGroup S][NormedSpace ℝ S]

theorem norm_linear_jet (F:S→L[ℝ]E)(j:ℕ)(j1:1≤j)(s:S):
    ‖iteratedFDeriv ℝ j F s‖≤‖F‖:=by
  obtain ⟨i,e⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  subst j;rw [←norm_iteratedFDeriv_fderiv]
  have eqn:fderiv ℝ F=(fun _=>F):=funext (fun _=>F.fderiv)
  rw [eqn];rcases i.eq_zero_or_pos with h|h
  · subst i;rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega:i≠0) F];simp

theorem left_diff_det {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    {f g:V→V}(hf:Differentiable ℝ f)(hg:Differentiable ℝ g)(inv:LeftInverse g f)(x:V):
    (fderiv ℝ f x).det≠0:=by
  have eqn:g∘f=id:=funext inv
  have der:(fderiv ℝ g (f x)).comp (fderiv ℝ f x)=ContinuousLinearMap.id ℝ V:=by
    rw [←fderiv_comp x (hg _) (hf _),eqn,fderiv_id]
  have p:=congrArg (fun M:V→L[ℝ]V=>M.det) der
  change LinearMap.det ((fderiv ℝ g (f x)).toLinearMap.comp (fderiv ℝ f x).toLinearMap)=LinearMap.det LinearMap.id at p
  rw [LinearMap.det_comp,LinearMap.det_id] at p
  intro zz;change LinearMap.det (fderiv ℝ f x).toLinearMap=0 at zz
  rw [zz,mul_zero] at p;exact zero_ne_one p

/-- A compact smooth physical fit constructs every chart needed for the probability bound.
The offset a can depend arbitrarily on the frozen data. The derivative and displacement
constants are independent of the numerical size of a, and of the scale h. -/
theorem implicit_coverage_chart {r:ℕ}(rp:1≤r)(g:E→E)(gd:ContDiff ℝ r g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ→E→E,∃J:ℝ, 1 ≤ J ∧ ∀(h:ℝ), |h|≤δ → (∀y,K h y=g (y+h • K h y)) ∧
    ∀(a:E)(T:S→L[ℝ]E),‖T‖≤1→∀(A:(E×S)→L[ℝ]E),‖A‖≤1→(∀z,A (z,0)=h • z)→
     let Φ:=fun q:E×S=> (q.1-T q.2)+K h (a+A q)
     ContDiff ℝ r Φ ∧ (∀s,Injective (fun z=>Φ (z,s))) ∧
     (∀z s,(fderiv ℝ (fun x=>Φ (x,s)) z).det≠0) ∧
     (∀s (U:Set E),(fun z=>Φ (z,s)) '' U=(fun y=>(y+T s)-g (a+A (y+T s,s))) ⁻¹' U) ∧
     (∀z s,‖(z-T s)-Φ (z,s)‖≤M) ∧ ∀q (i:ℕ),1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i Φ q‖≤J:=by
  obtain ⟨K,kd,fix,rev,jets⟩:=uniform_implicit rp g gd L lip M R δ M0 dp bound cut sm
  choose C rates using fun j:Fin (r+1)=>jets j.val (by omega)
  let D:=∑j:Fin (r+1),|C j|
  have D0:0≤D:=sum_nonneg (fun _ _=>abs_nonneg _)
  refine ⟨K,2+D,by linarith,?_⟩
  intro h hd;refine ⟨fix h hd,?_⟩
  intro a T tp A ap spatial Φ
  let P:(E×S)→L[ℝ]E:=ContinuousLinearMap.fst ℝ E S - T.comp (ContinuousLinearMap.snd ℝ E S)
  have pnorm:‖P‖≤2:=by
    apply P.opNorm_le_bound (by norm_num);intro q
    calc
      ‖P q‖ ≤ ‖q.1‖+‖T q.2‖:=norm_sub_le _ _
      _ ≤ ‖q‖ + 1 * ‖q‖:=add_le_add (by simp [Prod.norm_def]) ((T.le_opNorm _).trans (mul_le_mul tp (by simp [Prod.norm_def]) (norm_nonneg _) zero_le_one))
      _=2*‖q‖:=by ring
  let corr:=fun q:E×S=>K h (a+A q)
  have cd:ContDiff ℝ r corr:=(kd h).comp (contDiff_const.add A.contDiff)
  have fd:ContDiff ℝ r Φ:=P.contDiff.add cd
  have fr(s:S):ContDiff ℝ r (fun z=>Φ (z,s)):=fd.comp (contDiff_id.prodMk contDiff_const)
  let back:=fun (s:S)(y:E)=>(y+T s)-g (a+A (y+T s,s))
  have bd(s:S):ContDiff ℝ r (back s):=(contDiff_id.add contDiff_const).sub (gd.comp (contDiff_const.add (A.contDiff.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const))))
  have inv(s:S):LeftInverse (back s) (fun z=>Φ (z,s)):=by
    intro z
    let t:=K h (a+A (z,s))
    have eqn:Φ (z,s)+T s=z+t:=by dsimp only [Φ,t];abel
    have add:A (z+t,s)=A (z,s)+h • t:=by rw [←spatial,←map_add];simp
    dsimp only [back];rw [eqn,add,←add_assoc,←fix h hd]
    change z+t-t=z;abel
  have revInv(s:S):RightInverse (back s) (fun z=>Φ (z,s)):=by
    intro y
    let t:=g (a+A (y+T s,s))
    have sub:A (y+T s-t,s)=A (y+T s,s)-h • t:=by rw [←spatial,←map_sub];simp
    change (((y+T s-t)-T s)+K h (a+A (y+T s-t,s)))=y
    rw [sub,←add_sub_assoc,rev h hd];dsimp only [t];abel
  refine ⟨fd,fun s=>(inv s).injective,fun z s=>left_diff_det ((fr s).differentiable (by exact_mod_cast rp))
     ((bd s).differentiable (by exact_mod_cast rp)) (inv s) z,?_,?_,?_⟩
  · intro s U;ext y;constructor
    · rintro ⟨z,hz,rfl⟩;change back s (Φ (z,s))∈U;simpa only [inv s z] using hz
    · intro hy;exact ⟨back s y,hy,revInv s y⟩
  · intro z s;dsimp only [Φ];rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,fix h hd];apply bound
  · intro q i ip ir
    let j:Fin (r+1):=⟨i,by omega⟩
    have bq:=rates j h (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.norm_id_le) (a+A q)
    simp only [ContinuousLinearMap.id_apply] at bq
    have bc:‖iteratedFDeriv ℝ i corr q‖≤D:=(affine_jet_norm ir _ (kd h) A ap a q).trans (bq.trans ((le_abs_self (C j)).trans (single_le_sum (s:=univ) (fun k _=>abs_nonneg (C k)) (mem_univ j))))
    change ‖iteratedFDeriv ℝ i (fun x=>P x+corr x) q‖≤_
    rw [iteratedFDeriv_add_apply' (P.contDiff.contDiffAt) ((cd.of_le (by exact_mod_cast ir)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add ((norm_linear_jet P i ip q).trans pnorm) bc)
end SelfNormalized.ShapeInverse
