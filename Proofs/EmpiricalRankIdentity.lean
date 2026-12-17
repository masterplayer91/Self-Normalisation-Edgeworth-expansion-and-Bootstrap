import Self_Normalized_Bootstrap

open MeasureTheory Set Filter Real Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments

/-- Finite equally weighted cdf. The Boolean parameter selects the open or
closed half-line exactly, without assumptions on ties or zero denominators. -/
def ecdf {ι : Type*} [Fintype ι] (v:ι→ℝ) (closed:Bool) (x:ℝ) :ℝ:=by
  classical
  exact (∑i, if (if closed then v i≤x else v i<x) then (1:ℝ) else 0)/Fintype.card ι

private theorem ecdf_mono {ι : Type*} [Fintype ι] (v:ι→ℝ) {u x:ℝ} (hu:u<x) :
    ecdf v true u≤ecdf v false x:=by
  classical
  unfold ecdf; simp only [Bool.false_eq_true, ↓reduceIte]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum;intro i _
  by_cases h:v i≤u
  · simp [h,lt_of_le_of_lt h hu]
  · simp [h]; split <;> norm_num

/-- The strict empirical count is the cdf value immediately to the left of x,
including when x is outside the sample's support. -/
theorem left_interval {ι : Type*} [Fintype ι] (v:ι→ℝ) (x:ℝ) :
    ∃u:ℝ,u<x ∧ ∀z∈Ico u x,ecdf v true z=ecdf v false x:=by
  classical
  let B:=univ.filter (fun i:ι=>v i<x)
  by_cases empty:B.Nonempty
  · let V:=B.image v
    have vn:V.Nonempty:=empty.image _
    let u:=V.max' vn
    have um:u∈V:=max'_mem _ _
    obtain ⟨i,hi,vi⟩:=mem_image.mp um
    have ux:u<x:=by have:= (mem_filter.mp hi).2; rwa [vi] at this
    refine ⟨u,ux,?_⟩
    intro z hz
    have eq(j:ι):v j≤z ↔ v j<x:=by
      refine ⟨fun h=>h.trans_lt hz.2,fun hj=>?_⟩
      have jm:j∈B:=mem_filter.mpr ⟨mem_univ _,hj⟩
      exact (le_max' V _ (mem_image_of_mem v jm)).trans hz.1
    simp only [ecdf,Bool.false_eq_true,↓reduceIte,eq]
  · refine ⟨x-1,by linarith,?_⟩
    intro z hz
    have neg(j:ι):¬v j<x:=fun l=>empty ⟨j,mem_filter.mpr ⟨mem_univ _,l⟩⟩
    have nz(j:ι):¬v j≤z:=fun l=>neg _ (l.trans_lt hz.2)
    simp [ecdf,neg,nz]

theorem finite_quantile_rank_duality {ι : Type*} [Fintype ι] [Nonempty ι] (v:ι→ℝ)
    (x a:ℝ) (a0:0<a) (a1:a≤1) :
    x≤sInf {t:ℝ|a≤ecdf v true t} ↔ ecdf v false x<a:=by
  classical
  let S: Set ℝ:={t|a≤ecdf v true t}
  let V:Finset ℝ:=Finset.univ.image v
  have vn:V.Nonempty:=univ_nonempty.image _
  let l:=V.min' vn; let u:=V.max' vn
  have hL(i):l≤v i:=min'_le _ _ (mem_image_of_mem v (mem_univ i))
  have hU(i):v i≤u:=le_max' _ _ (mem_image_of_mem v (mem_univ i))
  have cp:0<(Fintype.card ι:ℝ):=by exact_mod_cast Fintype.card_pos
  have ss:S.Nonempty:=by
    refine ⟨u,?_⟩; change a≤ecdf v true u
    simpa [ecdf,hU,cp.ne'] using a1
  have below:BddBelow S:=by
    refine ⟨l,?_⟩;intro t ht; by_contra! hl
    have n(i):¬v i≤t:=fun hv=>(not_lt_of_ge ((hL i).trans hv)) hl
    change a≤ecdf v true t at ht; simp [ecdf,n] at ht; linarith
  constructor
  · intro hx; by_contra! bad
    obtain ⟨t,tx,c⟩:=left_interval v x
    have k:=c t ⟨le_rfl,tx⟩
    have mt:t∈S:=by change a≤ecdf v true t;rwa [k]
    exact (not_lt_of_ge (hx.trans (csInf_le below mt))) tx
  · intro small
    apply le_csInf ss
    intro t ht;by_contra! tx
    exact (not_lt_of_ge (ht.trans (ecdf_mono v tx))) small

/-- Second empirical rank of Algorithm 3; the outer comparison must be strict. -/
def strictRank {n p:ℕ} [NeZero n] [NeZero p] (x:Rows n p):ℝ:=
  ecdf (fun i:Fin n→Fin n=>empiricalRank (selected x i)) false (empiricalRank x)

theorem prepivot_iff_strictRank {n p:ℕ} [NeZero n] [NeZero p]
    (x:Rows n p) (a:ℝ) (a0:0<a) (a1:a≤1):
    prepivot x a ↔ strictRank x<a:=by
  apply finite_quantile_rank_duality (fun i:Fin n→Fin n=>empiricalRank (selected x i)) _ _ a0 a1

theorem coverage_eq_strict_rank {n p:ℕ} [NeZero n] [NeZero p]
    (P:RowLaw p) (a:ℝ) (a0:0<a) (a1:a≤1):
    coverage P (prepivot (n:=n)) a =
      (Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))).real {x | strictRank x<a}:=by
  unfold coverage;congr 2;ext x;exact prepivot_iff_strictRank x a a0 a1

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.coverage_eq_strict_rank
