import HD44.WZScalarDef
open Real MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace Envelope
variable {E ι : Type} {r : E → ℝ} {f g : ℝ → E → ℂ} {ε C : ℝ}


def Slow (r : E → ℝ) (b : E → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖b y‖ ≤ C * exp (ε * r y ^ 2)

def Sep (r : E → ℝ) (f : ℝ → E → ℂ) :=
  ∃ ι : Type, ∃ _ : Fintype ι, ∃ a : ℝ → ι → ℂ, ∃ b : ι → E → ℂ,
    (∀ i, Slow r (b i)) ∧ ∀ h y, f h y = ∑ i, a h i * b i y

theorem slow_const (r : E → ℝ) (c : ℂ) : Slow r (fun _ => c) := by
  intro ε e
  exact ⟨‖c‖, norm_nonneg _, fun y =>
    le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (by positivity))⟩

theorem Slow.mul {a b : E → ℂ} (ha : Slow r a) (hb : Slow r b) :
    Slow r (fun y => a y * b y) := by
  intro ε e
  obtain ⟨A,an,ba⟩ := ha (ε/2) (by positivity)
  obtain ⟨B,bn,bb⟩ := hb (ε/2) (by positivity)
  refine ⟨A*B,by positivity,fun y => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (ba y) (bb y) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add]
  congr 2
  ring

theorem Sep.prod (r : E → ℝ) (a : ℝ → ℂ) {b : E → ℂ} (hb : Slow r b) :
    Sep r (fun h y => a h * b y) := by
  refine ⟨Unit,inferInstance,fun h _ => a h,fun _ => b,fun _ => hb,?_⟩
  simp

theorem Sep.time (r : E → ℝ) (a : ℝ → ℂ) : Sep r (fun h _ => a h) := by
  simpa only [mul_one] using Sep.prod r a (slow_const r 1)

theorem Sep.space {b : E → ℂ} (hb : Slow r b) : Sep r (fun _ y => b y) := by
  simpa only [one_mul] using Sep.prod r (fun _ => 1) hb

theorem Sep.add (hf : Sep r f) (hg : Sep r g) : Sep r (fun h y => f h y + g h y) := by
  obtain ⟨ι,_,a,b,hb,eq⟩ := hf
  obtain ⟨κ,_,c,d,hd,eq'⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,fun h => Sum.elim (a h) (c h),Sum.elim b d,?_,?_⟩
  · rintro (i|j)
    · exact hb i
    · exact hd j
  · simp [Fintype.sum_sum_type,eq,eq']

theorem Sep.mul (hf : Sep r f) (hg : Sep r g) : Sep r (fun h y => f h y * g h y) := by
  obtain ⟨ι,_,a,b,hb,eq⟩ := hf
  obtain ⟨κ,_,c,d,hd,eq'⟩ := hg
  refine ⟨ι × κ,inferInstance,fun h i => a h i.1 * c h i.2,
    fun i y => b i.1 y * d i.2 y,fun i => (hb i.1).mul (hd i.2),?_⟩
  intro h y
  dsimp only
  rw [eq,eq',Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem Sep.pow (hf : Sep r f) (m : ℕ) : Sep r (fun h y => f h y ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Sep.time r (fun _ => 1)
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

theorem Sep.sum (s : Finset ι) {F : ι → ℝ → E → ℂ} (hf : ∀ i, Sep r (F i)) :
    Sep r (fun h y => ∑ i ∈ s, F i h y) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Sep.time r (fun _ => 0)
  | @insert a s ha ih => simp only [sum_insert ha]; exact (hf a).add ih

end Envelope
end HD44.Six.Counts.SparseRank.Tiles
