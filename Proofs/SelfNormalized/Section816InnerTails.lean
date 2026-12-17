/-
  Column-tail estimates and deletion widths at the original parent. The
  cited marked-column tail estimate is used only where the original column
  exceeds the cutoff. All columns of the bounded surrogate are handled by
  the proved Chernoff estimate.
-/
import SelfNormalized.Section816InnerAssemble

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {P : ProbabilityMeasure (Vec p)}
  {B C h M κ K M₆ s : ℝ} {x y : Rows n p} {bad : Set (Vec n)}
  {env : Fin p → ℝ}

theorem AgreeCols.colA_eq {T : Finset (Fin p)} (hxy : AgreeCols x y T)
    {j : Fin p} (hj : j ∈ T) : colA x j = colA y j := by
  funext i
  simp only [colA, dev, hxy j hj]

theorem AgreeCols.blockXD_eq {c₁ : ℝ} (hxy : AgreeCols x y (unmarkedSel c₁ x))
    (ν : ProbabilityMeasure ℝ) (c₀ : ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (s₀ s₁ E ω Cb : ℝ) (w : Vec n) :
    blockXD ν x (kfSel c₀ c₁ x) A (unmarkedSel c₁ x) s₀ s₁ E ω Cb w =
      blockXD ν y (kfSel c₀ c₁ x) A (unmarkedSel c₁ x) s₀ s₁ E ω Cb w := by
  have hw := hxy.weighted w
  have he : kfSel c₀ c₁ x (resample x w) = kfSel c₀ c₁ x (resample y w) := hw.keep_eq c₀
  have hq : ∀ j ∈ unmarkedSel c₁ x, ∀ l ∈ unmarkedSel c₁ x,
      qEntry ν (resample x w) A s₁ j l = qEntry ν (resample y w) A s₁ j l := by
    intro j hj l hl
    simp only [qEntry, corrS, cubX, quaY, hw.colA_eq hj, hw.colA_eq hl]
  unfold blockXD
  rw [he]
  congr 3
  exact sum_congr rfl fun j hj => sum_congr rfl fun l hl => by rw [hq j hj l hl]

theorem extraDel_source_le (ν : ProbabilityMeasure ℝ) (x y : Rows n p)
    (c₀ c₁ s : ℝ) {q : Fin p → ℝ} (ht : ColTailEnv ν y s bad q) (hq : ∀ d, 0 ≤ q d)
    {w : Vec n} (hw : w ∉ bad) :
    extraDel ν c₀ (kfSel c₀ c₁ x) (resample y w) s ≤
      ∑ j ∈ univ.filter (fun j => j ∉ unmarkedSel c₁ x), q j := by
  unfold extraDel
  refine (sum_le_sum (fun j _ => ht w hw j)).trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hq j)
  intro j hj
  obtain ⟨hj, hnj⟩ := mem_sdiff.mp hj
  exact mem_filter.mpr ⟨mem_univ _, fun hu => hnj (mem_inter.mpr ⟨hj, hu⟩)⟩

namespace InnerCuts

variable (R : InnerCuts ν B C h)

def parentTail (x : Rows n p) (s : ℝ) (j : Fin p) : ℝ :=
  colTailB B s (Real.sqrt (R.stripM x j))

open scoped Classical in
def originTail (x : Rows n p) (s : ℝ) (env : Fin p → ℝ) (j : Fin p) : ℝ :=
  if marked x (R.τ n p) j then env j else R.parentTail x s j

theorem parentTail_nonneg (x : Rows n p) (s : ℝ) (j : Fin p) : 0 ≤ R.parentTail x s j := by
  unfold parentTail colTailB
  positivity

theorem originTail_nonneg (x : Rows n p) (s : ℝ) (he : ∀ j, 0 ≤ env j) (j : Fin p) :
    0 ≤ R.originTail x s env j := by
  unfold originTail
  split_ifs
  · exact he j
  · exact R.parentTail_nonneg x s j

variable [NeZero n] [NeZero p]

theorem parent_tail (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    (hb : ∀ w ∉ bad, w ∈ R.good x) (hp : 0 < s) (hu : s ≤ C * Real.sqrt (logSize n p)) :
    ColTailEnv ν (R.parent x) s bad (R.parentTail x s) := by
  have hnm : ∀ j, ¬ marked (R.parent x) (R.τ n p) j := by
    rintro j ⟨i, hi⟩
    exact not_lt.mpr (abs_clampT_le _ (x i j) (R.τ_pos n p).le) hi
  have hE : MarkedTailEnvelope ν (R.parent x) (R.τ n p) s bad (R.parentTail x s) :=
    fun _ _ j hj => (hnm j hj).elim
  have hw := fun w hw => R.fields data hs hx (hb w hw)
  have htilt : ∀ j, ¬ marked (R.parent x) (R.τ n p) j →
      s * tailEps B (R.parent x) (R.τ n p) j * B ≤ 1 ∧
      s ^ 2 * tailEps B (R.parent x) (R.τ n p) j ^ 2 * (B ^ 2 + 1) ≤ 1 := by
    intro j _
    have he : tailEps B (R.parent x) (R.τ n p) j = Real.sqrt (R.stripM x j) := rfl
    rw [he, Real.sq_sqrt (R.stripM_bounds data hs hx j).1.le]
    obtain ⟨-, -, a, b⟩ := R.strip_levels data hs hx hp hu j
    exact ⟨a, by linarith⟩
  have ht := colTailEnv_of ν R.weights.1 (weight_bound_pos R.weights.1) (NeZero.pos n)
    (R.parent x) (R.τ_pos n p) hp hE (fun w hw' => (hw w hw').1)
    (fun w hw' => (hw w hw').2.1) (fun w hw' => (hw w hw').2.2.1)
    (fun j => (R.column data hs hx j).2.1) htilt
  intro w hw' j
  have h' := ht w hw' j
  rw [colTailQ, if_neg (hnm j)] at h'
  exact h'

theorem origin_tail (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    (hb : ∀ w ∉ bad, w ∈ R.good x) (hp : 0 < s) (hu : s ≤ C * Real.sqrt (logSize n p))
    (henv : MarkedTailEnvelope ν x (R.τ n p) s bad env) :
    ColTailEnv ν x s bad (R.originTail x s env) := by
  intro w hw j
  unfold originTail
  split_ifs with hj
  · exact henv w hw j hj
  · have hxy : AgreeCols x (R.parent x) {j} := by
      intro l hl i
      have hle : |x i j| ≤ R.τ n p := le_of_not_gt fun hi => hj ⟨i, hi⟩
      rw [mem_singleton.mp hl]
      exact (clampT_eq _ _ hle).symm
    have he : ∀ w', OrdinaryWildThreeHalves.column (resample (resample x w) w') j =
        OrdinaryWildThreeHalves.column (resample (resample (R.parent x) w) w') j :=
      fun w' => ((hxy.weighted w).weighted w').column_eq (mem_singleton_self j)
    simp_rw [he]
    exact R.parent_tail data hs hx hb hp hu w hw j

end InnerCuts
end Section811
end OrdinaryWildThreeHalves
