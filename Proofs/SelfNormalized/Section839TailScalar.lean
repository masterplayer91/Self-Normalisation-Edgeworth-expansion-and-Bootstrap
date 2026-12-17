import SelfNormalized.Section839TailMoment
import SelfNormalized.Section839TailWindow
noncomputable section
set_option maxHeartbeats 3100000

-- Scalar upper tails reproduced from OrdinaryWildThreeHalves, lines 7837–7950.
/-! ## A scalar self-normalized exceedance including small denominators -/

section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- Scalar fourth-moment upper tail with a Gaussian exponential and an
explicit polynomial prefactor. Both denominator regimes are included. -/
theorem scalar_self_normalized_tail {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (n:ℕ) [NeZero n] (X:α→ℝ) (xm:Measurable X) {M:ℝ}
    (fi:Integrable (fun x=>X x^4) (P:Measure α)) (xi:Integrable (fun x=>X x^2) (P:Measure α))
    (zero:(∫x,X x ∂(P:Measure α))=0) (var:(∫x,X x^2 ∂(P:Measure α))=1)
    (four:(∫x,X x^4 ∂(P:Measure α))≤M) {t:ℝ} (tp:0≤t) :
    (sample P n).real {x|t≤partialSN univ (fun i=>X (x i))}≤
    2*exp (-(n:ℝ)/(256*(4*(1+M))^2))+
    2*(1+exp 1)*(t+1)*exp (8*canonicalConstant*(1+M)*(t+1)^3 / sqrt n + (1-t^2)/2) := by
  let μ:=sample P n
  let Q:=fun x:Fin n→α=>∑i,X (x i)^2
  let S:=fun x:Fin n→α=>∑i,X (x i)
  let L:=2*(t+1)/sqrt n
  let F:=fun (x:Fin n→α) (l:ℝ)=>sqrt (Q x)*exp (l*S x-(l*sqrt (Q x))^2/2)
  let E:Set (Fin n→α):={x|(n:ℝ)/4≤Q x ∧ t≤S x/sqrt (Q x)}
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have sp:=sqrt_pos.mpr np
  have qn(x):0≤Q x:=sum_nonneg fun i _=>sq_nonneg _
  have M0:0≤M:=(integral_nonneg (μ:=(P:Measure α)) (fun x=>show 0≤X x^4 by positivity)).trans four
  have cp:0≤canonicalConstant:=by dsimp [canonicalConstant];positivity
  have qm:Measurable Q:=Finset.measurable_sum _ fun i _=>(xm.comp (measurable_pi_apply i)).pow_const 2
  have sm:Measurable S:=Finset.measurable_sum _ fun i _=>xm.comp (measurable_pi_apply i)
  have em:MeasurableSet E:=(measurableSet_le measurable_const qm).inter (measurableSet_le measurable_const (sm.div qm.sqrt))
  have fm:Measurable (Function.uncurry F):=by
    change Measurable (fun z:(Fin n→α)×ℝ=>sqrt (Q z.1)*exp (z.2*S z.1-(z.2*sqrt (Q z.1))^2/2))
    fun_prop
  have ident(x)(l:ℝ):F x l=sqrt (Q x)*∏i,quadraticWeight (l*X (x i)):=by
    dsimp only [F,quadraticWeight];rw [←Real.exp_sum]
    congr 2
    rw [sum_sub_distrib,←mul_sum,←sum_div,mul_pow,sq_sqrt (qn x)]
    have eq:(∑i,(l*X (x i))^2)=l^2*(Q x):=by dsimp only [Q];simp_rw [mul_pow];rw [mul_sum]
    rw [eq]
  let B:=(1+exp 1)*sqrt n*exp ((n:ℝ)*canonicalConstant*(1+M)*L^3)
  have bound(l)(hl:l∈Set.Icc 0 L):Integrable (fun x=>F x l) μ ∧ (∫x,F x l ∂μ)≤B:=by
    simp_rw [ident]
    obtain ⟨i,h⟩:=canonical_denominator_moment P n X xm fi xi zero var four l
    refine ⟨i,h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))⟩
    rw [abs_of_nonneg hl.1];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.1 hl.2 3) (by positivity)
  have lp:0≤L:=by dsimp [L];positivity
  have low(x)(hx:x∈E):exp ((t^2-1)/2)≤∫l in Set.Icc 0 L,F x l:=by
    obtain ⟨hQ,ht⟩:=hx
    have qpos:0<Q x:=lt_of_lt_of_le (by positivity:0<(n:ℝ)/4) hQ
    have vpos:=sqrt_pos.mpr qpos
    have cap:(t+1)/sqrt (Q x)≤L:=by
      apply (div_le_iff₀ vpos).mpr
      have root:sqrt n≤2*sqrt (Q x):=by nlinarith only [sq_sqrt np.le,sq_sqrt qpos.le,hQ,sqrt_nonneg (n:ℝ),vpos,sq_nonneg (sqrt n-2*sqrt (Q x))]
      dsimp only [L];rw [div_mul_eq_mul_div];apply (le_div_iff₀ sp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left root (show 0≤t+1 by linarith)]
    exact canonical_window_lower tp vpos ((le_div_iff₀ vpos).mp ht) cap
  have p:=integrated_window_bound μ F fm (fun x l=>mul_nonneg (sqrt_nonneg _) (exp_pos _).le) lp (exp_pos ((t^2-1)/2)) bound E em low
  have union:{x:Fin n→α|t≤partialSN univ (fun i=>X (x i))}⊆{x|Q x<(n:ℝ)/4}∪E:=by
    intro x hx;by_cases a:Q x<(n:ℝ)/4
    · exact Or.inl a
    · exact Or.inr ⟨le_of_not_gt a,hx⟩
  apply ((measureReal_mono union).trans (measureReal_union_le ..)).trans
  refine add_le_add (square_sum_lower_tail P n X xm fi xi var four) (p.trans_eq ?_)
  dsimp only [L,B]
  have alg(z:ℝ)(hp:z≠0):z^2*canonicalConstant*(1+M)*(2*(t+1)/z)^3-(t^2-1)/2=
      8*canonicalConstant*(1+M)*(t+1)^3/z+(1-t^2)/2:=by field_simp;ring
  have ep:(n:ℝ)*canonicalConstant*(1+M)*(2*(t+1)/sqrt n)^3-(t^2-1)/2=
      8*canonicalConstant*(1+M)*(t+1)^3/sqrt n+(1-t^2)/2:=by
    simpa only [sq_sqrt np.le] using alg (sqrt n) sp.ne'
  rw [←ep,Real.exp_sub];field_simp;ring

end OrdinaryWildThreeHalves
end

/-! ## Explicit bound for all discarded observed coordinates -/

section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- Two-sided price for a signed self-normalized sum of m observations. -/
def scalarTailPrice (M:ℝ) (m:ℕ) (t:ℝ) : ℝ :=
  2*(2*exp (-(m:ℝ)/(256*(4*(1+M))^2))+
    2*(1+exp 1)*(t+1)*exp (8*canonicalConstant*(1+M)*(t+1)^3 / sqrt m + (1-t^2)/2))

private theorem scalarTailPrice_nonneg (M:ℝ) (m:ℕ) {t:ℝ} (tp:0≤t):0≤scalarTailPrice M m t:=by unfold scalarTailPrice;positivity

theorem squared_self_normalized_tail {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (n:ℕ) [NeZero n] (X:α→ℝ) (xm:Measurable X) {M:ℝ}
    (fi:Integrable (fun x=>X x^4) (P:Measure α)) (xi:Integrable (fun x=>X x^2) (P:Measure α))
    (zero:(∫x,X x ∂(P:Measure α))=0) (var:(∫x,X x^2 ∂(P:Measure α))=1)
    (four:(∫x,X x^4 ∂(P:Measure α))≤M) {t:ℝ} (tp:0≤t) :
    (sample P n).real {x|t^2≤(partialSN univ (fun i=>X (x i)))^2}≤scalarTailPrice M n t:=by
  let Z:=fun x=>-X x
  have z4(x):Z x^4=X x^4:=by dsimp only [Z];ring
  have z2(x):Z x^2=X x^2:=by dsimp only [Z];ring
  have z0:(∫x,Z x ∂(P:Measure α))=0:=by dsimp only [Z];rw [integral_neg,zero,neg_zero]
  have b:=scalar_self_normalized_tail P n X xm fi xi zero var four tp
  have c:=scalar_self_normalized_tail P n Z xm.neg (by simpa only [z4] using fi) (by simpa only [z2] using xi) z0
    (by simpa only [z2] using var) (by simpa only [z4] using four) tp
  have flip(x:Fin n→α): partialSN univ (fun i=>Z (x i))=-(partialSN univ (fun i=>X (x i))):=by
    unfold partialSN;simp only [z2,Z,sum_neg_distrib,neg_div]
  have sub:{x:Fin n→α|t^2≤(partialSN univ (fun i=>X (x i)))^2}⊆
      {x|t≤partialSN univ (fun i=>X (x i))}∪{x|t≤partialSN univ (fun i=>Z (x i))}:=by
    intro x hx
    change t^2≤(partialSN univ (fun i=>X (x i)))^2 at hx
    change t≤_ ∨ t≤_;rw [flip]
    by_contra! h
    nlinarith only [hx,mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  apply ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
  exact (add_le_add b c).trans_eq (by dsimp [scalarTailPrice];ring)

end OrdinaryWildThreeHalves
end
end
