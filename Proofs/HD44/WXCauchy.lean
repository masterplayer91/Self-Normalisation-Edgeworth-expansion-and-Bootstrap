import HD44.WXSymbolRow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 2200000
variable {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {B : ℝ} {x v : Fin n → ℂ}

theorem symbol_fold_differentiable (hf : ContDiff ℂ ∞ f) (L : List (Fin n → ℂ)) :
    Differentiable ℂ (L.foldr symbolD f) := by
  suffices ContDiff ℂ ∞ (L.foldr symbolD f) from this.differentiable (by simp)
  induction L with
  | nil => exact hf
  | cons v L ih =>
    rw [List.foldr_cons]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fittedCumulant_word_differentiable (r : ℂ) (a : Fin n → ℂ) (L : List (Fin n → ℂ)) :
    Differentiable ℂ (L.foldr symbolD (fittedCumulant r a)) := by
  match L with
  | [] => exact fittedCumulant_differentiable r a
  | [v] =>
    rw [List.foldr_cons,List.foldr_nil,funext (fittedCumulant_D r a v)]
    unfold symbol2
    fun_prop
  | [v,w] =>
    rw [List.foldr_cons,List.foldr_cons,List.foldr_nil,funext (fittedCumulant_DD r a w v)]
    exact differentiable_const _
  | _ :: _ :: _ :: _ =>
    rw [fittedCumulant_higher r a _ (by simp)]
    exact differentiable_const _

theorem symbol_cauchy_unit (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (bd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (x + z • v) - g (x + z • v)‖ ≤ B) :
    ‖symbolD v f x - symbolD v g x‖ ≤ B := by
  let line := fun z : ℂ => x + z • v
  have dl : Differentiable ℂ line := by unfold line; fun_prop
  have d : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x
  have df : HasDerivAt (f ∘ line) (symbolD v f x) 0 := by
    simpa only [line,symbolD,zero_smul,add_zero] using
      (hf (line 0)).hasFDerivAt.comp_hasDerivAt 0 d
  have dg : HasDerivAt (g ∘ line) (symbolD v g x) 0 := by
    simpa only [line,symbolD,zero_smul,add_zero] using
      (hg (line 0)).hasFDerivAt.comp_hasDerivAt 0 d
  have m := (hf.comp dl).sub (hg.comp dl)
  rw [←(df.sub dg).deriv]
  refine le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (R:=1) (C:=B) zero_lt_one m.diffContOnCl ?_) (div_one _).le
  intro z hz
  exact bd z (le_of_eq (by simpa [Metric.mem_sphere] using hz))

theorem symbol_cauchy_at (L : List (Fin n → ℂ))
    (hf : ∀ L : List (Fin n → ℂ), Differentiable ℂ (L.foldr symbolD f))
    (hg : ∀ L : List (Fin n → ℂ), Differentiable ℂ (L.foldr symbolD g))
    (bd : ∀ z : Fin L.length → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖f (x + ∑ i,z i • L.get i) - g (x + ∑ i,z i • L.get i)‖ ≤ B) :
    ‖(L.foldr symbolD f) x - (L.foldr symbolD g) x‖ ≤ B := by
  induction L generalizing x with
  | nil => simpa using bd (fun _ => 0) (fun _ => by simp)
  | cons v L ih =>
    rw [List.foldr_cons,List.foldr_cons]
    apply symbol_cauchy_unit (hf L) (hg L)
    intro t ht
    apply ih
    intro z hz
    let u : Fin (L.length + 1) → ℂ := Fin.cons t z
    have hu : ∀ i, ‖u i‖ ≤ 1 := by
      intro i
      cases i using Fin.cases with
      | zero => simpa [u] using ht
      | succ i => simpa [u] using hz i
    have b := bd u hu
    simpa [u,Fin.sum_univ_succ,add_assoc] using b

/-- Mark each occurrence by a separate variable, even for repeated
directions. Unit-circle extraction incurs no factorial loss. -/
theorem symbol_cauchy (L : List (Fin n → ℂ))
    (hf : ∀ L : List (Fin n → ℂ), Differentiable ℂ (L.foldr symbolD f))
    (hg : ∀ L : List (Fin n → ℂ), Differentiable ℂ (L.foldr symbolD g))
    (bd : ∀ z : Fin L.length → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖f (∑ i,z i • L.get i) - g (∑ i,z i • L.get i)‖ ≤ B) :
    ‖(L.foldr symbolD f) 0 - (L.foldr symbolD g) 0‖ ≤ B :=
  symbol_cauchy_at L hf hg (fun z hz => by simpa only [zero_add] using bd z hz)

end HD44.Six.Counts.SparseRank.Tiles
