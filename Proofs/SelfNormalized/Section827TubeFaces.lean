import SelfNormalized.Section827PopFaces
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.Specification (correl)
open SelfNormalized.CubeDensityChart
variable [NeZero p] [NeZero n] {D H T κ η t₁ t₂ : ℝ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p}

omit [NeZero p] [NeZero n] in
/-- The two one-sided kernel errors retain the common scatter cutoff.
This is essential when taking their difference outside the good event. -/
theorem cut_faces (q:KernelLaw n T w K) (tn:0≤T)
    (clip:∀v,χ v∈Icc (0:ℝ) 1) (z:RankPlane p)
    (eq:χ z.2≠0 → chartWidth d₀ t z.2=exactWidth d₀ t z.2):
    let v:=(movingCube d₀ t).indicator (fun _=>(1:ℝ)) z
    (bandTrial 4 n (lower w χ d₀ t) z).re ≤ χ z.2*v+T/(n:ℝ)^2 ∧
    χ z.2*v ≤ (bandTrial 4 n (upper w χ d₀ t) z).re+T/(n:ℝ)^2:=by
  intro v
  have h:0≤T/(n:ℝ)^2:=div_nonneg tn (sq_nonneg _)
  unfold lower upper
  rw [box_identity q,box_identity q]
  by_cases b:χ z.2=0
  · simp [b,h]
  obtain ⟨l,r⟩:=box_squeeze (χ:=fun _=>1) q tn (exact_gap d₀ t z (chartWidth d₀ t) (eq b)) rfl
  rw [box_identity q,one_mul] at l r
  have u:=mul_le_of_le_one_left h (clip z.2).2
  have a:=mul_le_mul_of_nonneg_left l (clip z.2).1
  have c:=mul_le_mul_of_nonneg_left r (clip z.2).1
  rw [mul_add] at a c
  exact ⟨a.trans (add_le_add le_rfl u),c.trans (add_le_add le_rfl u)⟩

/-- A pointwise nonnegative smooth majorant of the half-open raw rank
strip on the good-scatter event. There is no exceptional-set charge on
the right, even when the observed scatter is outside the chart. -/
theorem tube_faces (cor:Correlation (correl P) κ U) (kp:0<κ) (up:0<U) (dp:0<D)
    (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2) (ep:0<η)
    (ready:ChartReady η D H (correl P) χ) (q:KernelLaw n T w K) (tn:0≤T)
    (le:1/(n:ℝ)^2≤η/(16*(p:ℝ))) (cut:∀v,2*D<‖v‖ → χ v=0)
    (hd:d₀∉badScatter P n D) (h₁:t₁∈Icc η (1-η)) (h₂:t₂∈Icc η (1-η))
    (lt:t₁<t₂) (x:Rows n p):
    ({y:Rows n p|y∉badScatter P n D ∧ t₁<rawRank y ∧ rawRank y≤t₂}:Set _).indicator
        (fun _=>(1:ℝ)) x ≤
      (bandTrial 4 n (upper w χ d₀ t₂) (point x+center d₀)).re-
      (bandTrial 4 n (lower w χ d₀ t₁) (point x+center d₀)).re+2*T/(n:ℝ)^2:=by
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  obtain ⟨clip,hit,_,_⟩:=ready le d₀ near t₁ h₁ w q.wc q.bd
  let z:=point x+center d₀
  let v:=fun t:ℝ=>(movingCube d₀ t).indicator (fun _=>(1:ℝ)) z
  have faces (t:ℝ) (ht:t∈Icc η (1-η)):
      (bandTrial 4 n (lower w χ d₀ t) z).re ≤ χ z.2*v t+T/(n:ℝ)^2 ∧
      χ z.2*v t ≤ (bandTrial 4 n (upper w χ d₀ t) z).re+T/(n:ℝ)^2:=by
    apply cut_faces q tn clip z
    intro nz
    have norm:‖z.2‖≤2*D:=le_of_not_gt (fun h=>nz (cut _ h))
    exact funext fun i=>(cor.local_width kp up dp ds small ep ht near
      (show ‖z.2‖≤3*D by linarith) i 0).2.2.2.1
  have e₁:rawRank x≤t₁ ↔ z∈movingCube d₀ t₁:=
    self_rank x d₀ (ep.trans_le h₁.1) (by linarith [h₁.2])
  have e₂:rawRank x≤t₂ ↔ z∈movingCube d₀ t₂:=
    self_rank x d₀ (ep.trans_le h₂.1) (by linarith [h₂.2])
  refine le_trans (b:=χ z.2*(v t₂-v t₁)) ?_ ?_
  · by_cases m:x∈{y:Rows n p|y∉badScatter P n D ∧ t₁<rawRank y ∧ rawRank y≤t₂}
    · rw [indicator_of_mem m]
      have hh:χ z.2=1:=(hit z.2 (shift_inside dp hd m.1)).1
      unfold v
      rw [hh,indicator_of_mem (e₂.mp m.2.2),indicator_of_not_mem
        (mt e₁.mpr (not_le.mpr m.2.1)),sub_zero,one_mul]
    rw [indicator_of_not_mem m]
    apply mul_nonneg (clip z.2).1
    apply sub_nonneg.mpr
    unfold v
    by_cases e:z∈movingCube d₀ t₁
    · rw [indicator_of_mem e,indicator_of_mem (e₂.mp ((e₁.mpr e).trans lt.le))]
    rw [indicator_of_not_mem e]
    exact indicator_nonneg (fun _ _=>zero_le_one) z
  rw [mul_sub]
  change _≤ (bandTrial 4 n (upper w χ d₀ t₂) z).re-
      (bandTrial 4 n (lower w χ d₀ t₁) z).re+2*T/(n:ℝ)^2
  rw [mul_div_assoc]
  linarith only [(faces t₁ h₁).1,(faces t₂ h₂).2]

#print axioms tube_faces

end SelfNormalized.TwoRunBounds.Pop
end
