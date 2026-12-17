import EmpiricalRankIdentity
open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments

/-- On the interior of an interval, a continuous approximation to the *closed*
finite cdf is also an approximation to its strict version at the same error.
This handles the atomic inner and outer empirical experiments. -/
theorem strict_cdf_close {ι:Type*} [Fintype ι] (v:ι→ℝ) (g:ℝ→ℝ)
    {l r x e:ℝ}(lx:l<x)(xr:x≤r)(cont:ContinuousAt g x)
    (bound:∀t∈Icc l r,|ecdf v true t-g t|≤e):
    |ecdf v false x-g x|≤e:=by
  obtain ⟨u,ux,flat⟩:=left_interval v x
  have hl:∀ᶠ t:ℝ in 𝓝[<] x,l<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lx)
  have hu:∀ᶠ t:ℝ in 𝓝[<] x,u<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ux)
  have ht:∀ᶠ t:ℝ in 𝓝[<] x,t<x := self_mem_nhdsWithin
  apply le_of_tendsto ((continuousAt_const.sub cont).abs.continuousWithinAt (s:=Iio x))
  filter_upwards [hl,hu,ht] with t tl tu tx
  have h:=bound t ⟨tl.le,tx.le.trans xr⟩
  rwa [flat t ⟨tu.le,tx⟩] at h

/-- The exact *observable* second rank is approximated by its continuous
signed transport at the first rank of the same sample, whenever that rank is
central. The bound on the right may depend arbitrarily on the parent. -/
theorem observed_rank_close {n p:ℕ} [NeZero n] [NeZero p] (x:Rows n p)
    (g:ℝ→ℝ){l r d:ℝ}(central:empiricalRank x∈Ioc l r)
    (cg:ContinuousAt g (empiricalRank x)) (fit:∀t∈Icc l r,
      |empirical x {y|empiricalRank y≤t}-g t|≤d):
    |strictRank x-g (empiricalRank x)|≤d:=
  strict_cdf_close (fun i:Fin n→Fin n=>empiricalRank (selected x i)) g central.1 central.2 cg fit

/-- Quantile-free brackets for a two-level empirical calibration: a central
observed rank is only needed for estimating the local approximation; this
lemma also brackets all outside ranks via the actual conditional cdf. -/
theorem sample_brackets {n p:ℕ} [NeZero n] [NeZero p] (x:Rows n p) {a:ℝ}
    (a0:0<a)(a1:a≤1) (G:ℝ→ℝ)(l r d:ℝ) (lr:l<r) (cont:ContinuousOn G (Icc l r))
    (fit:∀t∈Icc l r,|empirical x {y|empiricalRank y≤t}-G t|≤d)
    (low:G l+d<a) (high:a<G r-d):
    (empiricalRank x≤l ∨ (empiricalRank x∈Ioo l r ∧ G (empiricalRank x)<a-d) →
       prepivot x a) ∧
    (prepivot x a → empiricalRank x<r ∧
      (empiricalRank x≤l ∨ G (empiricalRank x)<a+d)):=by
  let v:=fun i:Fin n→Fin n=>empiricalRank (selected x i)
  let H:=empiricalRank x
  have hc(t:ℝ)(tt:t∈Ioo l r):ContinuousAt G t:=
    (cont.continuousAt (Icc_mem_nhds tt.1 tt.2))
  have near(t:ℝ)(tt:t∈Ioo l r):|ecdf v false t-G t|≤d:=
    strict_cdf_close v G tt.1 tt.2.le (hc t tt) fit
  have left(t:ℝ)(tl:t≤l):ecdf v false t<a:=by
    have hb: ecdf v false t≤ecdf v true l:=by
      classical
      unfold ecdf;simp only [Bool.false_eq_true, ↓reduceIte]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum;intro i _
      by_cases h:v i<t
      · simp [h,(h.le.trans tl)]
      · simp [h];split <;> norm_num
    have f:=abs_le.mp (fit l ⟨le_rfl,lr.le⟩)
    change _ ∧ ecdf v true l-G l≤d at f
    linarith only [f.2,hb,low]
  have right(t:ℝ)(rt:r≤t): a≤ecdf v false t:=by
    -- Use the left limit at r; continuity at this endpoint is only one-sided.
    obtain ⟨u,ur,flat⟩:=left_interval v r
    have hl:∀ᶠ z:ℝ in 𝓝[<] r,l<z := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lr)
    have hu:∀ᶠ z:ℝ in 𝓝[<] r,u<z := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ur)
    have he:∀ᶠ z:ℝ in 𝓝[<] r,z<r := self_mem_nhdsWithin
    have stay:∀ᶠ z:ℝ in 𝓝[<] r,z∈Icc l r:= by
      filter_upwards [hl,he] with z z1 z2 using ⟨z1.le,z2.le⟩
    have cr:Tendsto G (𝓝[<] r) (𝓝 (G r)):= (cont r ⟨lr.le,le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr stay))
    have bd:∀ᶠ z:ℝ in 𝓝[<] r,G z-d≤ecdf v false t:=by
      filter_upwards [hl,hu,he] with z zl zu zr
      have f:=abs_le.mp (fit z ⟨zl.le,zr.le⟩)
      have h:ecdf v true z≤ecdf v false t:=by
        classical
        unfold ecdf;simp only [Bool.false_eq_true,↓reduceIte]
        apply div_le_div_of_nonneg_right _ (by positivity);apply Finset.sum_le_sum;intro i _
        by_cases w:v i≤z
        · simp [w,w.trans_lt (zr.trans_le rt)]
        · simp [w];split <;>norm_num
      change -d≤ecdf v true z-G z ∧ _ at f
      linarith only [f.1,h]
    exact high.le.trans (le_of_tendsto (cr.sub tendsto_const_nhds) bd)
  change (H≤l ∨ H∈Ioo l r ∧ G H<a-d → _) ∧ (_ → H<r ∧ (H≤l ∨ G H<a+d))
  rw [prepivot_iff_strictRank x a a0 a1]
  change (H≤l ∨ H∈Ioo l r ∧ G H<a-d → ecdf v false H<a) ∧ _
  constructor
  · rintro (ll|⟨tt,z⟩)
    · exact left H ll
    · linarith only [(abs_le.mp (near H tt)).2,z]
  · intro acc
    change ecdf v false H<a at acc
    have rr:H<r:=lt_of_not_ge (fun nh=>not_lt_of_ge (right H nh) acc)
    refine ⟨rr,?_⟩
    by_cases cl:H≤l
    · exact Or.inl cl
    · right; linarith only [(abs_le.mp (near H ⟨lt_of_not_ge cl,rr⟩)).1,acc]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.sample_brackets
