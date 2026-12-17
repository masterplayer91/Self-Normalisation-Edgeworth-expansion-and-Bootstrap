import MarkedMoment

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk

theorem partial_fin_sum {ι : Type*} {k:ℕ} (s:Finset ι) (F:ι→(Fin k→ℂ)→ℂ)
    (h:∀ i∈s,sourceLineRegular (F i)) (w:List (Fin k)) (x:Fin k→ℂ) :
    orderedPartial (fun t=>∑ i∈s,F i t) w x=∑ i∈s,orderedPartial (F i) w x := by
  induction w generalizing x with
  | nil=>rfl
  | cons j w ih=>
    simp only [orderedPartial,ih]
    exact (HasDerivAt.sum (fun i hi=>((h i hi w x j) 0).hasDerivAt)).deriv

theorem partial_finite_tsum {ι : Type*} [Finite ι] {k:ℕ} (F:ι→(Fin k→ℂ)→ℂ)
    (h:∀ i,sourceLineRegular (F i)) (w:List (Fin k)) (x:Fin k→ℂ) :
    orderedPartial (fun t=>∑' i,F i t) w x=∑' i,orderedPartial (F i) w x := by
  letI := Fintype.ofFinite ι
  simp only [tsum_fintype]
  exact partial_fin_sum _ _ (fun i _=>h i) w x

/-- The degree fibre, including the Gaussian normalization in T. -/
abbrev rowDegree (d:ℕ) := {v:ℕ×ℕ // v.1+2*v.2=d}
instance rowDegreeFinite (d:ℕ) : Finite (rowDegree d) := by
  let f : rowDegree d→Fin (d+1)×Fin (d+1) := fun v=>
    ⟨⟨v.1.1,by have:=v.2; omega⟩,⟨v.1.2,by have:=v.2; omega⟩⟩
  apply Finite.of_injective f
  intro x y e
  exact Subtype.ext (Prod.ext (congrArg (fun t:Fin (d+1)×Fin (d+1)=>t.1.val) e)
    (congrArg (fun t:Fin (d+1)×Fin (d+1)=>t.2.val) e))

def sampleScale {Ω : Type*} (S:Ω→ℂ) (a b:ℕ) (y:Ω) :=
    S y^a/(a.factorial:ℂ)/(b.factorial:ℂ)

/-- Exact source derivatives of the literal scalar projection coefficient:
numerator powers, square powers, Gaussian subtraction (inside T) and every
repeated source are retained. -/
theorem actual_coefficient_partials {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} (S T : Ω → ℂ) (V : Fin k → Ω → ℂ)
    (hs : Measurable S) (ht : Measurable T) (hv : ∀ i, Measurable (V i))
    (K : ℝ) (hK : 0 ≤ K) (bd : ∀ y, ‖S y‖ ≤ K ∧ ‖T y‖ ≤ K ∧ ∀ i, ‖V i y‖ ≤ K)
    (d:ℕ) (w : List (Fin k)) (src : Fin k → ℂ) :
    orderedPartial (fun x=>markedRowCoefficient μ S (fun y=>T y+∑ i,x i*V i y) d) w src =
      ∑' h:rowDegree d, (h.1.2.descFactorial w.length:ℂ) *
        ∫ y, (sampleScale S h.1.1 h.1.2 y * wordValue V w y)*
          (T y+∑ i,src i*V i y)^(h.1.2-w.length) ∂μ := by
  let W (h:rowDegree d) := sampleScale S h.1.1 h.1.2
  have wm (h:rowDegree d) : Measurable (W h) := ((hs.pow_const _).div_const _).div_const _
  let L (h:rowDegree d) := K^h.1.1 * ‖(h.1.1.factorial:ℂ)⁻¹‖*‖(h.1.2.factorial:ℂ)⁻¹‖
  have wb (h:rowDegree d) (y:Ω) : ‖W h y‖ ≤ L h := by
    simp only [W,sampleScale,L,div_eq_mul_inv,norm_mul,norm_pow]
    gcongr;exact (bd y).1
  let F (h:rowDegree d) := fun x : Fin k→ℂ=> ∫y,W h y*(T y+∑ i,x i*V i y)^h.1.2 ∂μ
  have rep : (fun x:Fin k→ℂ=>markedRowCoefficient μ S (fun y=>T y+∑ i,x i*V i y) d) =
      (fun x=>∑' h:rowDegree d,F h x) := by
    funext x
    change (∑' h:rowDegree d,_) = _
    apply tsum_congr
    intro h
    apply integral_congr_ae
    filter_upwards with y
    dsimp [F,W,sampleScale];ring
  have reg (h:rowDegree d) : sourceLineRegular (F h) :=
    sourceLineRegular_smooth _ (sourceMoment_smooth μ T V ht hv K hK (fun y=>(bd y).2) _ _
      (wm h) (L h) (by unfold L;positivity) (wb h))
  rw [rep,partial_finite_tsum F reg]
  apply tsum_congr;intro h
  exact affine_moment_partials μ T (W h) V ht (wm h) hv (max K (L h)) (hK.trans (le_max_left ..))
    (fun y=>⟨(bd y).2.1.trans (le_max_left ..),(wb h y).trans (le_max_right ..),
      fun i=>((bd y).2.2 i).trans (le_max_left ..)⟩) _ _ _

/-- Fully expanded finite sample proxy, with the same curvature coefficient,
radial cutoff and Gaussian-centered square source as the population bound. -/
theorem actual_marked_jet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} (S T : Ω → ℂ) (V : Fin k → Ω → ℂ)
    (hs : Measurable S) (ht : Measurable T) (hv : ∀ i, Measurable (V i))
    (K : ℝ) (hK : 0 ≤ K) (bd : ∀ y, ‖S y‖ ≤ K ∧ ‖T y‖ ≤ K ∧ ∀ i, ‖V i y‖ ≤ K)
    (m:ℕ) (c:Fin k→ℂ) (δ:ℝ) :
    sourceMarkSum (fun x=>∑ j∈Finset.range (m+1),
      markedRowCoefficient μ S (fun y=>T y+∑ i,x i*V i y) j) m (curvatureMultiCoeff c δ) =
      ∑ r∈Finset.range (m+1),∑ b:Sym (Fin k) r,curvatureMultiCoeff c δ r b *
        (∑ j∈Finset.range (m+1),∑' h:rowDegree j, (h.1.2.descFactorial r:ℂ) *
          ∫ y, (sampleScale S h.1.1 h.1.2 y * ∏ i,(V i y)^b.val.count i)*
            (T y)^(h.1.2-r) ∂μ) := by
  classical
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro b _
  congr 1
  rw [partial_fin_sum _ _ (fun j _=>sourceLineRegular_smooth _ (markedRowCoefficient_smooth μ S T V hs ht hv K hK bd j))]
  have len : b.val.toList.length=r := (Multiset.length_toList _).trans b.property
  have val (y:Ω) : wordValue V b.val.toList y=∏ i,(V i y)^b.val.count i := by
    unfold wordValue
    rw [Finset.prod_list_map_count]
    have eq (i : Fin k) : b.val.toList.count i = b.val.count i := by
      rw [←Multiset.coe_count,Multiset.coe_toList]
    simp only [eq]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have hin : i ∉ b.val := by simpa using hi
    rw [Multiset.count_eq_zero_of_not_mem hin, pow_zero]
  simp only [actual_coefficient_partials μ S T V hs ht hv K hK bd,len,val,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
end SelfNormalized.ProjectionDisk
