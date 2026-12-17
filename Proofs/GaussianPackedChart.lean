import GaussianReferenceSteps
import ImplicitCoverageChart
open MeasureTheory Real Set Finset Function
open scoped ContDiff NNReal
noncomputable section
namespace SelfNormalized.GaussianReference
open ShapeInverse
variable {E V S:Type}
  [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][ProperSpace E]
  [NormedAddCommGroup V][NormedSpace ℝ V][CompleteSpace V][ProperSpace V]
  [NormedAddCommGroup S][NormedSpace ℝ S]

/-- In the lifted state only the subspace injected through B participates
in the Gaussian noise. Nuisance derivatives are taken on the full lifted state. -/
theorem injected_inverse {r:ℕ}(rp:1≤r)(B:E→L[ℝ]V)(T:V→L[ℝ]E)(left:∀x,T (B x)=x)
    (g:V→E)(gd:ContDiff ℝ r g)(L:ℝ≥0)(lip:LipschitzWith L (fun x=>B (g x)))
    (M R δ:ℝ)(mp:0≤M)(dp:0<δ)(gb:∀x,‖B (g x)‖≤M)(gc:∀x,R<‖x‖→g x=0)
    (small:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ→V→E,(∀h,ContDiff ℝ r (K h)) ∧
    (∀h,|h|≤δ→∀y,K h y=g (y+h • B (K h y))) ∧
    (∀h,|h|≤δ→∀y,K h (y-h • B (g y))=g y) ∧
    ∀j≤r,∃C:ℝ,∀h y,‖iteratedFDeriv ℝ j (K h) y‖≤C:=by
  let G:=fun x=>B (g x)
  have cs:ContDiff ℝ r G:=B.contDiff.comp gd
  obtain ⟨W,wd,fixw,revw,jets⟩:=uniform_implicit rp G cs L lip M R δ mp dp gb (fun x nx=>by simp [G,gc x nx]) small
  refine ⟨fun h=>T ∘ W h,fun h=>T.contDiff.comp (wd h),?_,?_,?_⟩
  · intro h hd y
    have a:=fixw h hd y
    have b: B (T (W h y))=W h y:=by nth_rw 1 [a];dsimp only [G];rw [left];exact a.symm
    change T (W h y)=g (y+h • B (T (W h y)))
    rw [b];exact (congrArg T a).trans (left _)
  · intro h hd y
    exact (congrArg T (revw h hd y)).trans (left _)
  · intro i ir
    obtain ⟨C,b⟩:=jets i ir
    refine ⟨‖T‖*C,fun h y=>?_⟩
    rw [T.iteratedFDeriv_comp_left (wd h).contDiffAt (by exact_mod_cast ir)]
    apply (T.norm_compContinuousMultilinearMap_le _).trans
    exact mul_le_mul_of_nonneg_left (by simpa using b h (ContinuousLinearMap.id ℝ V) ContinuousLinearMap.norm_id_le y) (norm_nonneg _)

theorem gaussian_injected_chart {r:ℕ}(rp:1≤r)(B:E→L[ℝ]V)(proj:V→L[ℝ]E)(left:∀x,proj (B x)=x)(g:V→E)(gd:ContDiff ℝ r g)
    (L:ℝ≥0)(lip:LipschitzWith L (fun x=>B (g x)))(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖B (g x)‖≤M)(V₀:ℝ)(disp:∀x,‖g x‖≤V₀)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ→V→E,∃J:ℝ, 1 ≤ J ∧ ∀(h:ℝ), |h|≤δ → (∀y,K h y=g (y+h • B (K h y))) ∧
    ∀(a:V)(T:S→L[ℝ]E),‖T‖≤1→∀(A:(E×S)→L[ℝ]V),‖A‖≤1→(∀z,A (z,0)=h • B z)→
     let Φ:=fun q:E×S=> (q.1-T q.2)+K h (a+A q)
     ContDiff ℝ r Φ ∧ (∀s,Injective (fun z=>Φ (z,s))) ∧
     (∀z s,(fderiv ℝ (fun x=>Φ (x,s)) z).det≠0) ∧
     (∀s (U:Set E),(fun z=>Φ (z,s)) '' U=(fun y=>(y+T s)-g (a+A (y+T s,s))) ⁻¹' U) ∧
     (∀z s,‖(z-T s)-Φ (z,s)‖≤V₀) ∧ ∀q (i:ℕ),1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i Φ q‖≤J:=by
  obtain ⟨K,kd,fix,rev,jets⟩:=injected_inverse rp B proj left g gd L lip M R δ M0 dp bound cut sm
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
    have add:A (z+t,s)=A (z,s)+h • B t:=by rw [←spatial,←map_add];simp
    dsimp only [back];rw [eqn,add,←add_assoc,←fix h hd]
    change z+t-t=z;abel
  have revInv(s:S):RightInverse (back s) (fun z=>Φ (z,s)):=by
    intro y
    let t:=g (a+A (y+T s,s))
    have sub:A (y+T s-t,s)=A (y+T s,s)-h • B t:=by rw [←spatial,←map_sub];simp
    change (((y+T s-t)-T s)+K h (a+A (y+T s-t,s)))=y
    rw [sub,←add_sub_assoc,rev h hd];dsimp only [t];abel
  refine ⟨fd,fun s=>(inv s).injective,fun z s=>left_diff_det ((fr s).differentiable (by exact_mod_cast rp))
     ((bd s).differentiable (by exact_mod_cast rp)) (inv s) z,?_,?_,?_⟩
  · intro s U;ext y;constructor
    · rintro ⟨z,hz,rfl⟩;change back s (Φ (z,s))∈U;simpa only [inv s z] using hz
    · intro hy;exact ⟨back s y,hy,revInv s y⟩
  · intro z s;dsimp only [Φ];rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,fix h hd];apply disp
  · intro q i ip ir
    let j:Fin (r+1):=⟨i,by omega⟩
    have bq:=rates j h (a+A q)
    have bc:‖iteratedFDeriv ℝ i corr q‖≤D:=(affine_jet_norm ir _ (kd h) A ap a q).trans (bq.trans ((le_abs_self (C j)).trans (single_le_sum (s:=univ) (fun k _=>abs_nonneg (C k)) (mem_univ j))))
    change ‖iteratedFDeriv ℝ i (fun x=>P x+corr x) q‖≤_
    rw [iteratedFDeriv_add_apply' (P.contDiff.contDiffAt) ((cd.of_le (by exact_mod_cast ir)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add ((norm_linear_jet P i ip q).trans pnorm) bc)
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.gaussian_injected_chart
