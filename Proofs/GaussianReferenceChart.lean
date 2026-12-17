import UniformParameterInverse
import ImplicitCoverageChart
open MeasureTheory Real Set Finset Function
open scoped NNReal ContDiff
noncomputable section
namespace SelfNormalized.GaussianReference
open ShapeInverse
variable {E Θ:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][ProperSpace E]
  [NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
variable {S:Type*}[NormedAddCommGroup S][NormedSpace ℝ S]

/-- Invert the numerator feedback and control all derivatives jointly in the
numerator and the deterministic scatter and tensor marks. -/
theorem joint_nuisance_inverse {r:ℕ}(rp:1≤r)(g:E×Θ→E)(sm:ContDiff ℝ r g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(small:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ→E×Θ→E,(∀h,ContDiff ℝ r (K h)) ∧
    (∀h,|h|≤δ→∀v:E×Θ,K h v=g (v+(h • K h v,0))) ∧
    (∀h,|h|≤δ→∀v:E×Θ,K h (v-(h • g v,0))=g v) ∧
    ∀j≤r,∃C:ℝ,∀h x,‖iteratedFDeriv ℝ j (K h) x‖≤C:=by
  let F:=fun z:E×Θ=>(g z,(0:Θ))
  have fm:ContDiff ℝ r F:=sm.prodMk contDiff_const
  have fl:LipschitzWith L F:=lip.prodMk (LipschitzWith.const 0) |>.weaken (by simp)
  have fb(z):‖F z‖≤M:=by simp [F,Prod.norm_def,bound,le_max_iff,M0]
  have fc(z)(a:R<‖z‖):F z=0:=by simp [F,cut _ a]
  obtain ⟨W,wc,fixw,revw,jets⟩:=uniform_implicit rp F fm L fl M R δ M0 dp fb fc small
  let P: (E×Θ)→L[ℝ]E:=ContinuousLinearMap.fst ℝ E Θ
  have pn:‖P‖≤1:=P.opNorm_le_bound zero_le_one (fun z=>by simp [P,Prod.norm_def])
  refine ⟨fun h=>P ∘ W h,fun h=>P.contDiff.comp (wc h),?_,?_,?_⟩
  · intro h hh v
    have z:(W h v).2=0:=congrArg Prod.snd (fixw h hh v)
    have eq:h • W h v=(h • (P ∘ W h) v,(0:Θ)):=by ext <;>simp [P,z]
    exact (congrArg Prod.fst (fixw h hh v)).trans (by rw [eq])
  · intro h hh v
    have eq:h • F v=(h • g v,(0:Θ)):=by simp [F]
    simpa only [←eq] using congrArg Prod.fst (revw h hh v)
  · intro j jr
    obtain ⟨C,bd⟩:=jets j jr
    refine ⟨C,fun h x=>?_⟩
    have b:=bd h (ContinuousLinearMap.id ℝ (E×Θ)) ContinuousLinearMap.norm_id_le x
    simp only [ContinuousLinearMap.id_apply] at b
    rw [P.iteratedFDeriv_comp_left (wc h).contDiffAt (by exact_mod_cast jr)]
    exact ((P.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) pn)).trans b

theorem joint_nuisance_chart {r:ℕ}(rp:1≤r)(g:E×Θ→E)(gd:ContDiff ℝ r g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ→E×Θ→E,∃J:ℝ, 1 ≤ J ∧ ∀(h:ℝ), |h|≤δ → (∀y,K h y=g (y+(h • K h y,0))) ∧
    ∀(a:E×Θ)(T:S→L[ℝ]E),‖T‖≤1→∀(A:(E×S)→L[ℝ](E×Θ)),‖A‖≤1→(∀z,A (z,0)=(h • z,0))→
     let Φ:=fun q:E×S=> (q.1-T q.2)+K h (a+A q)
     ContDiff ℝ r Φ ∧ (∀s,Injective (fun z=>Φ (z,s))) ∧
     (∀z s,(fderiv ℝ (fun x=>Φ (x,s)) z).det≠0) ∧
     (∀s (U:Set E),(fun z=>Φ (z,s)) '' U=(fun y=>(y+T s)-g (a+A (y+T s,s))) ⁻¹' U) ∧
     (∀z s,‖(z-T s)-Φ (z,s)‖≤M) ∧ ∀q (i:ℕ),1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i Φ q‖≤J:=by
  obtain ⟨K,kd,fix,rev,jets⟩:=joint_nuisance_inverse rp g gd L lip M R δ M0 dp bound cut sm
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
    have add:A (z+t,s)=A (z,s)+(h • t,0):=by rw [←spatial,←map_add];simp
    dsimp only [back];rw [eqn,add,←add_assoc,←fix h hd]
    change z+t-t=z;abel
  have revInv(s:S):RightInverse (back s) (fun z=>Φ (z,s)):=by
    intro y
    let t:=g (a+A (y+T s,s))
    have sub:A (y+T s-t,s)=A (y+T s,s)-(h • t,0):=by rw [←spatial,←map_sub];simp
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
    have bq:=rates j h (a+A q)
    have bc:‖iteratedFDeriv ℝ i corr q‖≤D:=(affine_jet_norm ir _ (kd h) A ap a q).trans (bq.trans ((le_abs_self (C j)).trans (single_le_sum (s:=univ) (fun k _=>abs_nonneg (C k)) (mem_univ j))))
    change ‖iteratedFDeriv ℝ i (fun x=>P x+corr x) q‖≤_
    rw [iteratedFDeriv_add_apply' (P.contDiff.contDiffAt) ((cd.of_le (by exact_mod_cast ir)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add ((norm_linear_jet P i ip q).trans pnorm) bc)
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.joint_nuisance_chart
