import PopulationGaussian
import Total

open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder Experiments RowCoefficient

private theorem reindex_cons {p n:ℕ} (F:(Fin (n+1)→Fin p)→ℝ) :
    ∑w,F w=∑j:Fin p,∑w:Fin n→Fin p,F (Fin.cons j w) := by
  let e:= Fin.consEquiv (fun _:Fin (n+1)=>Fin p)
  rw [←e.sum_comp F,Fintype.sum_prod_type];rfl

/-- Reindex the labels of any given ordered location/scale pattern. The
Gaussian integral need only be invariant under permutation of the
derivative word. -/
theorem pattern_reindex {p:ℕ} (r:ℕ) (pat:Fin r→Bool) :
    ∃a b:ℕ, a+2*b=patternGrade pat ∧
      ∀D:List (Slot p)→ℝ, (∀ w z:List (Slot p),List.Perm w z→D w=D z) →
      (∑lab:Fin r→Fin p,D (List.ofFn (make pat lab)))=∑x:Fin a→Fin p,∑y:Fin b→Fin p,D (typedWord x y) := by
  induction r with
  | zero=>refine ⟨0,0,by simp [patternGrade],fun D _=>?_⟩;simp [typedWord]
  | succ r ih=>
    let pat' (i:Fin r):=pat i.succ
    obtain ⟨a,b,h,ind⟩:=ih pat'
    have grade:patternGrade pat=(if pat 0 then 2 else 1)+patternGrade pat' :=by
      unfold patternGrade;rw [Fin.sum_univ_succ]
    have seq (j:Fin p) (u:Fin r→Fin p) : List.ofFn (make pat (Fin.cons j u)) =
        (if pat 0 then Sum.inr j else Sum.inl j)::List.ofFn (make pat' u) := by
      rw [List.ofFn_succ]
      simp [make,pat'];rfl
    cases type:pat 0 with
    | false=>
      refine ⟨a+1,b,by rw [grade,type,←h];simp;omega,?_⟩
      intro D perm
      rw [reindex_cons,reindex_cons (fun x:Fin (a+1)→Fin p=>∑y:Fin b→Fin p,D (typedWord x y))]
      apply Finset.sum_congr rfl;intro j _
      simp only [seq,type,Bool.false_eq_true,if_false]
      have t:=ind (fun w=>D (.inl j::w)) (fun u v hv=>perm _ _ (hv.cons _))
      change (∑u:Fin r→Fin p,D (.inl j::List.ofFn (make pat' u)))=_ at t
      rw [t];apply Finset.sum_congr rfl;intro x _
      apply Finset.sum_congr rfl;intro y _;apply perm
      simp only [typedWord,List.ofFn_cons,List.map_cons]
      exact (List.perm_middle ..).symm
    | true=>
      refine ⟨a,b+1,by rw [grade,type,←h];simp;omega,?_⟩
      intro D perm
      rw [reindex_cons]
      simp only [seq,type,if_true]
      have t (j:Fin p) :=ind (fun w=>D (.inr j::w)) (fun u v hv=>perm _ _ (hv.cons _))
      simp only at t
      simp_rw [t]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro x _
      rw [reindex_cons];apply Finset.sum_congr rfl;intro j _
      apply Finset.sum_congr rfl;intro y _
      simp only [typedWord,List.ofFn_cons,List.map_cons,List.cons_append]

def gaussianOrderConstant (κ:ℝ):=exp 4*max 1 (262144/sqrt κ)

/-- The Gaussian quantity required by the true-vs-winsorized coefficient
transfer, for arbitrary patterns, without any extra operator estimate. -/
theorem population_mixedGaussianBound {p:ℕ} (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (hk:0<κ) (hK:0<K) (stand:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B) (m:ℕ) :
    mixedGaussianBound A B (gaussianOrderConstant κ) (sqrt (ell p)) (sqrt (gaussianBoundary A B 0)) m := by
  classical
  intro r pat _
  let F:=gaussianBoundary A B
  let D (w:List (Slot p)):=|evalWord F w 0|
  have sym (w w':List (Slot p)) (pm:List.Perm w w') : D w=D w' :=congrArg abs (population_word_perm P A hk hK stand sp fac rect pm)
  obtain ⟨a,b,deg,repr⟩:=pattern_reindex (p:=p) r pat
  change (∑lab:Fin r→Fin p,D (List.ofFn (make pat lab)))≤_
  rw [repr D sym,←deg]
  change tensorMass F a b≤_
  have h:=population_gaussian_tensor hp P A hk hK stand sp fac rect a b
  dsimp only at h
  let d:=a+2*b
  let g:=sqrt (F 0)
  let x:=sqrt (ell p)
  let K0:=max 1 (262144/sqrt κ)
  let c:=max 1 ((sqrt κ*safeRadius (ell p))⁻¹)
  change tensorMass F a b≤(gaussianOrderConstant κ*(d:ℝ))^d*g*x^d
  change tensorMass F a b≤ exp 4*g*(d.factorial:ℝ)*c^d at h
  have pp:(1:ℝ)≤p:=by exact_mod_cast hp
  have el:1≤ell p:=by unfold ell;linarith [log_nonneg pp]
  have x1:1≤x:=by simpa [x] using sqrt_le_sqrt el
  have kg:1≤K0:=le_max_left ..
  have x0:0<x:=by linarith
  have g0:0≤g:=sqrt_nonneg _
  by_cases hd:d=0
  · have ha:a=0:=by dsimp [d] at hd;omega
    have hb:b=0:=by dsimp [d] at hd;omega
    rw [hd,ha,hb];simp only [tensorMass,typedWord,List.ofFn_zero,List.map_nil,List.nil_append,evalWord,
        Finset.univ_unique,Finset.sum_singleton,pow_zero,one_mul,mul_one]
    have pr:0≤F 0:=ENNReal.toReal_nonneg
    have pr1:F 0≤1:=by
      exact measureReal_le_one
    rw [abs_of_nonneg pr]
    change F 0≤sqrt (F 0)
    nlinarith [sq_sqrt pr,sqrt_nonneg (F 0),mul_nonneg (sqrt_nonneg (F 0)) (sub_nonneg.mpr pr1)]
  · have c0:0≤c:=(show (0:ℝ)≤1 by norm_num).trans (le_max_left ..)
    have eq:(sqrt κ*safeRadius (ell p))⁻¹=262144/sqrt κ*x:=by
      unfold safeRadius;change (sqrt κ*((1/262144:ℝ)/x))⁻¹=_
      field_simp [(sqrt_pos.2 hk).ne',x0.ne']
    have cb:c≤K0*x:=by
      apply max_le
      · nlinarith [mul_nonneg (sub_nonneg.mpr kg) x0.le]
      · rw [eq];exact mul_le_mul_of_nonneg_right (le_max_right ..) x0.le
    have fact:(d.factorial:ℝ)≤(d:ℝ)^d:=by exact_mod_cast Nat.factorial_le_pow d
    have cp:=pow_le_pow_left₀ c0 cb d
    have ex:exp 4≤(exp 4)^d:=by
      simpa only [pow_one] using (pow_le_pow_right₀ (one_le_exp (by norm_num : (0:ℝ)≤4)) (show 1≤d by omega))
    have fac0:0≤(d.factorial:ℝ):=by positivity
    apply h.trans
    calc
      exp 4*g*(d.factorial:ℝ)*c^d ≤ (exp 4)^d*g*((d:ℝ)^d)*(K0*x)^d := by
        gcongr
      _ = _ := by unfold gaussianOrderConstant;dsimp only [K0];simp only [mul_pow];ring

end SelfNormalized.GrowingGaussian
