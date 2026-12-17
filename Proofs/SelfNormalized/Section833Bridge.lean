import SelfNormalized.Section833Quantiles
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


/-- Suffices to bracket the outer level and to approximate the first
CDF from both sides. The extra error is allowed to depend on the rows. -/
theorem window_transfer [IsProbabilityMeasure μ] (F O : α → ℝ → ℝ)
    (S V Z w u : α → ℝ) (η a s f : ℝ) (fp : 0 < f) (E G : Set α)
    (approx : ∀ x ∉ E, |V x-Z x| ≤ w x)
    (tests : ∀ x ∉ G, ∃ b δ e : ℝ, Window (F x) (O x) η a (S x) b f (V x) s δ e ∧
                                         δ+e ≤ f*u x) :
    |μ.real {x | doubleEvent (F x) (O x) η a (S x)} - μ.real {x | Z x ≤ s}| ≤
      μ.real E + μ.real G + μ.real (closeBand Z (fun x => w x + u x) s) := by
  let A := E ∪ G ∪ closeBand Z (fun x => w x + u x) s
  let T := {x | doubleEvent (F x) (O x) η a (S x)}
  let Q := {x | Z x ≤ s}
  have eq (x) (hx : x ∉ A) : x ∈ T ↔ x ∈ Q := by
    have c := abs_le.mp (approx x fun h => hx (Or.inl (Or.inl h)))
    obtain ⟨b,δ,e,j,z⟩ := tests x fun h => hx (Or.inl (Or.inr h))
    have d : w x+u x < |Z x-s| := lt_of_not_ge fun h => hx (Or.inr h)
    constructor
    · intro t
      change Z x ≤ s
      refine le_of_not_gt fun r => ?_
      rw [abs_of_pos (sub_pos.mpr r)] at d
      have l : u x < V x-s := by linarith only [d,c.1]
      exact j.sandwich.2 (z.trans_lt (mul_lt_mul_of_pos_left l fp)) t
    · intro t
      change Z x ≤ s at t
      rw [abs_of_nonpos (sub_nonpos.mpr t)] at d
      have l : V x-s < -u x := by linarith only [d,c.2]
      apply j.sandwich.1
      exact (mul_lt_mul_of_pos_left l fp).trans_le (by rw [mul_neg];exact neg_le_neg z)
  have p : μ.real A ≤ μ.real E + μ.real G + μ.real (closeBand Z (fun x => w x+u x) s) :=
    (measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) le_rfl)
  have v : T ⊆ Q ∪ A := fun x h => or_iff_not_imp_right.mpr fun hx => (eq x hx).mp h
  have t : Q ⊆ T ∪ A := fun x h => or_iff_not_imp_right.mpr fun hx => (eq x hx).mpr h
  have e := (measureReal_mono (μ:=μ) v).trans ((measureReal_union_le ..).trans (add_le_add le_rfl p))
  have l := (measureReal_mono (μ:=μ) t).trans ((measureReal_union_le ..).trans (add_le_add le_rfl p))
  change |μ.real T-μ.real Q| ≤ _
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [e]⟩

#print axioms window_transfer

/-- The common displacement cancels between the calibration level and
the CDF at the two local endpoints. M is the population correction,
G is the fitted correction before refitting, and T the extra correction. -/
theorem calibrated_offsets {a F M G T s f δ e : ℝ}
    (ap : a = F+M) (fp : 0 < f) :
    let b := a-T
    let t := s-(G+T-M)/f
    (F+f*((t-(δ+e)/f)-s)+G = b-δ-e) ∧
    (F+f*((t+(δ+e)/f)-s)+G = b+δ+e) := by
  intro b t
  unfold b t
  rw [ap]
  have u : f*((G+T-M)/f) = G+T-M := mul_div_cancel₀ _ fp.ne'
  have v : f*((δ+e)/f) = δ+e := mul_div_cancel₀ _ fp.ne'
  constructor <;> linarith only [u,v]

#print axioms calibrated_offsets


end OrdinaryWildThreeHalves.Calibration
