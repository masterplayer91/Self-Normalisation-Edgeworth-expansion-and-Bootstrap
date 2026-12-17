import DominatedFit
import UniformParameterInverse
open Set Function Real Metric
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open ShapeInverse
variable {E Θ:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][CompleteSpace E]
    [NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ]

/-- Uniform implicit displacement for arbitrary small operator eB, including
diagonal weights 1,h,h²,h³ in different lifted coordinates. The extra space is
used in the deterministic inverse, never in a Fourier or Cramér assumption. -/
theorem operator_fit_inverse {r:ℕ}(rp:1≤r)(g:E×Θ→E)(gd:ContDiff ℝ r g)
    (M R:ℝ)(M0:0≤M)(bound:∀z,‖g z‖≤M)(cut:∀z,R<‖z‖→g z=0):
    ∃δ:ℝ,0<δ ∧ ∃K:Θ→(E→L[ℝ]E)→ℝ→E→E,(∀t B e,ContDiff ℝ r (K t B e)) ∧
      (∀t B,‖B‖≤1→∀e,|e|≤δ→∀x,K t B e x=g (x+e • B (K t B e x),t)) ∧
      (∀t B,‖B‖≤1→∀e,|e|≤δ→∀x,K t B e (x-e • B (g (x,t)))=g (x,t)) ∧
      ∀j≤r,∃C:ℝ,∀t B e x,‖iteratedFDeriv ℝ j (K t B e) x‖≤C:=by
  obtain ⟨r',re⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:r≠0)
  let P:=E→L[ℝ]E
  let V:=(E×E)×(Θ×P)
  let X:V→E:=fun w=>g (w.1.2,w.2.1)
  let F:V→E×E:=fun w=>(X w,w.2.2 (X w))
  have sx:ContDiff ℝ r X:=gd.comp ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))
  have sb:ContDiff ℝ r (fun w:V=>w.2.2):=contDiff_snd.comp contDiff_snd
  have fs:ContDiff ℝ r F:=sx.prodMk (sb.clm_apply sx)
  let R₀:=max 1 R
  let ball:=Metric.closedBall (0:V) R₀
  obtain ⟨J,U,L,M',R',δ',_,incl,ag,jd,jl,mp,dp,jb,jcut,js,jzero⟩:=compact_fit_dominated (V:=E×E)
    ball (isCompact_closedBall _ _) r' F (fun _ _=>by simpa only [re,Nat.succ_eq_add_one] using fs.contDiffAt)
  have jreg:ContDiff ℝ r J:=by rw [re];exact jd
  obtain ⟨W,wc,fixw,revw,jets⟩:=uniform_parameter_inverse rp J jreg L jl M' R' δ' mp dp jb jcut js
  let d:=min δ' (1/(1+M+M'))
  have pp:0<1+M+M':=by linarith
  have d0:0<d:=lt_min dp (one_div_pos.mpr pp)
  have small(e:ℝ)(he:|e|≤d): (abs e) *M≤1 ∧ (abs e) *M'≤1:=by
    have rd:=he.trans (min_le_right _ _)
    have x:(abs e) *(1+M+M')≤1:=(le_div_iff₀ pp).mp rd
    exact ⟨(mul_le_mul_of_nonneg_left (by linarith: M≤1+M+M') (abs_nonneg _)).trans x,
       (mul_le_mul_of_nonneg_left (by linarith: M'≤1+M+M') (abs_nonneg _)).trans x⟩
  have ident(t:Θ)(B:P)(hb:‖B‖≤1)(a x:E)(ha:‖a‖≤1):
      J ((a,x),(t,B))=(g (x,t),B (g (x,t))):=by
    by_cases inside:‖(x,t)‖≤R
    · apply ag;apply incl
      simp only [ball,R₀,Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at inside ⊢
      exact max_le (max_le (ha.trans (le_max_left ..)) ((le_max_left _ _).trans (inside.trans (le_max_right ..))))
        (max_le ((le_max_right _ _).trans (inside.trans (le_max_right ..))) (hb.trans (le_max_left ..)))
    · have eq:=cut (x,t) (lt_of_not_ge inside)
      have z:F ((a,x),(t,B))=0:=by simp [F,X,eq]
      rw [jzero _ z];simp [eq]
  let K:=fun (t:Θ)(B:P)(e:ℝ)(x:E)=>(W (t,B) e (0,x)).1
  have sk(t B e):ContDiff ℝ r (K t B e):=contDiff_fst.comp ((wc (t,B) e).comp (contDiff_const.prodMk contDiff_id))
  refine ⟨d,d0,K,sk,?_,?_,?_⟩
  · intro t B hb e ed x
    let v:=W (t,B) e (0,x)
    have fix:v=J ((0,x)+e • v,(t,B)):=fixw (t,B) e (ed.trans (min_le_left _ _)) (0,x)
    have vn:‖v‖≤M':=fix ▸ jb _
    have av:‖e • v.1‖≤1:=by
      rw [norm_smul,Real.norm_eq_abs];exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans vn) (abs_nonneg _)).trans (small e ed).2
    have Y:v=(g (x+e • v.2,t),B (g (x+e • v.2,t))):=by
      have q:=ident t B hb (e • v.1) (x+e • v.2) av
      have eqp:(0,x)+e • v=(e • v.1,x+e • v.2):=by ext <;>simp
      rw [eqp] at fix;exact fix.trans q
    have Y1:v.1=g (x+e • v.2,t):=congrArg Prod.fst Y
    have Y2:v.2=B v.1:=(congrArg Prod.snd Y).trans (congrArg B Y1.symm)
    change v.1=g (x+e • B v.1,t);simpa only [←Y2] using Y1
  · intro t B hb e ed x
    let u:=g (x,t)
    have ua:‖e • u‖≤1:=by rw [norm_smul,Real.norm_eq_abs];exact (mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)).trans (small e ed).1
    have q:=ident t B hb (e • u) x ua
    have eq:=revw (t,B) e (ed.trans (min_le_left _ _)) (e • u,x)
    rw [q] at eq
    have p:(e • u,x)-e • (g (x,t),B (g (x,t)))=(0,x-e • B u):=by ext <;>simp [u]
    rw [p] at eq;exact congrArg Prod.fst eq
  · intro j jr
    obtain ⟨C,jb⟩:=jets j jr
    let A:E→L[ℝ](E×E):=(0:E→L[ℝ]E).prod (ContinuousLinearMap.id ℝ E)
    let P₁:(E×E)→L[ℝ]E:=ContinuousLinearMap.fst ℝ E E
    have al:‖A‖≤1:=A.opNorm_le_bound zero_le_one (fun v=>by simp [A,Prod.norm_def])
    have pl:‖P₁‖≤1:=P₁.opNorm_le_bound zero_le_one (fun v=>by simp [P₁,Prod.norm_def])
    refine ⟨C,?_⟩
    intro t B e x
    let f:=W (t,B) e ∘ A
    have fs:ContDiff ℝ r f:=(wc (t,B) e).comp A.contDiff
    have eq:K t B e=P₁ ∘ f:=by funext y;simp [K,f,A,P₁]
    rw [eq,P₁.iteratedFDeriv_comp_left fs.contDiffAt (by exact_mod_cast jr)]
    apply (P₁.norm_compContinuousMultilinearMap_le _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) pl).trans
    change ‖iteratedFDeriv ℝ j (W (t,B) e ∘ A) x‖≤C
    rw [A.iteratedFDeriv_comp_right (wc (t,B) e) x (by exact_mod_cast jr)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg A) al)).trans (jb (t,B) e (A x))
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_fit_inverse
