import EmpiricalPrepivotComposition
noncomputable section
open MeasureTheory Set Real
namespace SelfNormalized.EmpiricalPrepivot
open Experiments

/-- The exact conditional empirical cube cdf in a given increasing coordinate. -/
def fittedCubeCDF {n p} [NeZero n] [NeZero p] (x:Rows n p) (G:ℝ→ℝ) (z:ℝ):ℝ:=
  ecdf (fun i:Fin n→Fin n=>G (maximum .absolute (selected x i))) true z

theorem fittedCubeCDF_mono {n p} [NeZero n] [NeZero p] (x:Rows n p) (G:ℝ→ℝ):
    Monotone (fittedCubeCDF x G):=by
  classical
  intro s t st;unfold fittedCubeCDF ecdf;simp only [↓reduceIte]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum;intro i _
  by_cases h:G (maximum .absolute (selected x i))≤s
  · simp [h,h.trans st]
  · simp [h];split <;>norm_num

theorem fittedCubeCDF_at_observed {n p} [NeZero n] [NeZero p] (x:Rows n p) (G:ℝ→ℝ)
    (g:StrictMonoOn G (Ici 0)):
    fittedCubeCDF x G (G (maximum .absolute x))=empiricalRank x:=by
  classical
  have nn(y:Rows n p):maximum .absolute y∈Ici (0:ℝ):=by
    have h:∀j,coordScore .absolute (component y j)≤maximum .absolute y:=(maximum_le_iff ..).mp le_rfl
    exact (abs_nonneg (component y (Classical.arbitrary (Fin p)))).trans (h _)
  have iff(i:Fin n→Fin n):G (maximum .absolute (selected x i))≤G (maximum .absolute x) ↔
      maximum .absolute (selected x i)≤maximum .absolute x:=g.le_iff_le (nn _) (nn _)
  simp [fittedCubeCDF,ecdf,empiricalRank,empirical,iff]

/-- Local analytic inputs. No regularity is imposed on the empirical cdfs.
The two cdfs and their error widths refer to the same observed parent. -/
structure LocalPair where
  A : ℝ→ℝ
  B : ℝ→ℝ
  l : ℝ
  r : ℝ
  l' : ℝ
  r' : ℝ
  u : ℝ
  e₁ : ℝ
  e₂ : ℝ
  width : ℝ

def LocalPair.center (R:LocalPair) (a:ℝ):ℝ:=a-R.A a-R.B a

def LocalPair.valid {ι:Type*} [Fintype ι] (R:LocalPair) (v:ι→ℝ) (f:ℝ→ℝ) (a:ℝ):Prop:=
  0≤R.u ∧ R.u≤1/8 ∧ 0≤R.e₁ ∧ 0≤R.e₂ ∧ 0<R.width ∧
  16*(R.e₁+R.e₂+R.u^2)≤R.width ∧ |R.A a|≤R.u ∧ |R.B a|≤R.u ∧
  (∀t∈Icc R.l R.r,|f t-(t+R.A t)|≤R.e₁ ∧ |R.A t-R.A a|≤R.u*|t-a|) ∧
  (∀t∈Icc R.l' R.r',|ecdf v true t-(t+R.B t)|≤R.e₂) ∧
  (∀t∈Icc R.l' R.r',|R.B t-R.B a|≤R.u*|t-a|) ∧
  (∀t∈Ioo R.l' R.r',ContinuousAt R.B t) ∧
  (∀j∈({(-1:ℝ),1}:Finset ℝ), let t:=R.center a+j*R.width
    t∈Icc R.l R.r ∧ f t∈Ioo R.l' R.r')

theorem local_coverage_transfer {n p} [NeZero n] [NeZero p]
    (P:RowLaw p) (a:ℝ) (a0:0<a) (a1:a≤1) (G:Rows n p→ℝ→ℝ)
    (R:Rows n p→LocalPair) (bad:Set (Rows n p))
    (mono:∀x∉bad,StrictMonoOn (G x) (Ici 0))
    (fit:∀x∉bad,(R x).valid (fun i:Fin n→Fin n=>empiricalRank (selected x i)) (fittedCubeCDF x (G x)) a):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
    let H:=fun x=>G x (maximum .absolute x)
    let T:=fun x=>(R x).center a
    |coverage P (prepivot (n:=n)) a - a| ≤
      |μ.real {x|H x≤T x}-a| + μ.real bad + μ.real {x | |H x-T x| ≤ (R x).width}:=by
  intro μ H T
  let E:={x:Rows n p|prepivot x a}
  let F:={x:Rows n p|H x≤T x}
  let S:={x:Rows n p | |H x-T x| ≤ (R x).width}
  have same(x:Rows n p)(nb:x∉bad)(ns:x∉S):x∈E↔x∈F:=by
    let L:=R x
    obtain ⟨u0,us,e10,e20,wp,bud,aa,ba,fr,so,bl,bc,i⟩:=fit x nb
    have pr:=two_cdf_composition (fun j:Fin n→Fin n=>empiricalRank (selected x j))
      (fittedCubeCDF x (G x)) L.A L.B (fittedCubeCDF_mono x (G x)) (H:=H x)
      u0 us e10 e20 wp bud aa ba fr so bl bc i
    have ev: x∈E ↔ ecdf (fun j:Fin n→Fin n=>empiricalRank (selected x j)) false
        (fittedCubeCDF x (G x) (H x))<a:=by
      rw [show H x=G x (maximum .absolute x) from rfl,fittedCubeCDF_at_observed _ _ (mono x nb)]
      exact prepivot_iff_strictRank x a a0 a1
    have outside:(R x).width < |H x-T x| :=lt_of_not_ge ns
    change (H x≤T x-L.width → _) ∧ (_→H x<T x+L.width) at pr
    change _ ↔ H x≤T x
    rw [ev]
    rcases lt_or_ge (H x) (T x) with left|right
    · rw [abs_of_nonpos (sub_nonpos.mpr left.le)] at outside
      exact iff_of_true (pr.1 (by change H x≤T x-(R x).width;linarith)) left.le
    · rw [abs_of_nonneg (sub_nonneg.mpr right)] at outside
      constructor
      · intro e;have z:=pr.2 e;change H x<T x+(R x).width at z;linarith
      · intro h;exfalso;linarith
  have left:E⊆F∪(bad∪S):=by
    intro x ex;by_cases b:x∈bad;exact Or.inr (Or.inl b)
    by_cases s:x∈S;exact Or.inr (Or.inr s)
    exact Or.inl ((same x b s).mp ex)
  have right:F⊆E∪(bad∪S):=by
    intro x fx;by_cases b:x∈bad;exact Or.inr (Or.inl b)
    by_cases s:x∈S;exact Or.inr (Or.inr s)
    exact Or.inl ((same x b s).mpr fx)
  have l:μ.real E≤μ.real F+(μ.real bad+μ.real S):=
    (measureReal_mono left).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  have r:μ.real F≤μ.real E+(μ.real bad+μ.real S):=
    (measureReal_mono right).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  change |μ.real E-a|≤|μ.real F-a|+μ.real bad+μ.real S
  refine abs_le.mpr ⟨?_,?_⟩ <;>linarith only [l,r,abs_le.mp (le_refl |μ.real F-a|)]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.local_coverage_transfer
