import HD44.RMomentMajor
import HD44.RMoment
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {m k : ℕ} {S : Set (Vec m)} {c B L q : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {θ : V → Directions m} {x : V} {vs : List V}

def majorPrice (c B L : ℝ) : ℝ := 193 * momentCost c B L

theorem majorPrice_one (c B L : ℝ) : 1 ≤ majorPrice c B L :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (momentCost_one c B L)

variable [NeZero m]

private lemma bounded_sum {α : Type} (s : Finset α) (f : α → Space m → ℝ) {P : ℝ}
    (u : ∀ a ∈ s, Integrable (f a) (law m) ∧ (∫ z, f a z ∂law m) ≤ P) :
    Integrable (fun z => ∑ a ∈ s, f a z) (law m) ∧
      (∫ z, ∑ a ∈ s, f a z ∂law m) ≤ s.card * P := by
  refine ⟨integrable_finset_sum _ (fun a ha => (u a ha).1),?_⟩
  rw [integral_finset_sum _ (fun a ha => (u a ha).1)]
  exact (sum_le_sum (fun a ha => (u a ha).2)).trans_eq (by simp)

private lemma major_card (len : vs.length ≤ 6) :
    (vs.sublists.toFinset.card : ℝ) ≤ 64 := by
  have h := List.toFinset_card_le vs.sublists
  rw [List.length_sublists] at h
  exact_mod_cast h.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) len).trans_eq
    (show 2^6 = (64:ℕ) by decide))

private lemma mask_id (ms : MeasurableSet S) :
    Integrable (mask S) (law m) ∧ (∫ z, mask S z ∂law m) = (freq m).real S := by
  have a : Integrable (mask S) (law m) := by
    simpa [weight] using (marked_weight ms 0).1
  refine ⟨a,?_⟩
  rw [triple a]
  simp [mask,integral_indicator_one ms]

theorem major_bound (ms : MeasurableSet S) (cp : 0 < c) (cq : c ≤ q)
    (kp : 1 ≤ k) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (base : exp (-(L*k)*(1+q^2)) ≤ (freq m).real S)
    (len : vs.length ≤ 6) (bd : rowsSmall θ x vs (B*k/q^2)) :
    Integrable (fun z => mask S z * major θ x vs z) (law m) ∧
    (∫ z,mask S z * major θ x vs z ∂law m)
      ≤ majorPrice c B L ^ k * (freq m).real S := by
  let u := fun ws (i : Fin 3) (z : Space m) =>
    mask S z * (|weight i z|^12 + |dot (row θ x ws i) z.2.2|^12)
  have b := bounded_sum vs.sublists.toFinset (fun ws z => ∑ i : Fin 3, u ws i z)
    (fun ws hw => bounded_sum univ (u ws) (fun i _ =>
      masked_moment ms cp cq kp bn ln base (bd ws
        (List.mem_sublists.mp (List.mem_toFinset.mp hw)) i) i))
  obtain ⟨ia,ma⟩ := mask_id ms
  simp only [major,mul_add _ (1:ℝ),mul_one,mul_sum]
  refine ⟨ia.add b.1,?_⟩
  rw [integral_add ia b.1,ma]
  refine (add_le_add le_rfl b.2).trans ?_
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat,majorPrice,mul_pow]
  have h := one_le_pow₀ (n:=k) (momentCost_one c B L)
  have a := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 193) (show k ≠ 0 by omega)
  have p := measureReal_nonneg (μ:=freq m) (s:=S)
  have mpos := mul_nonneg (zero_le_one.trans h) p
  linarith only [le_mul_of_one_le_left p h,mul_le_mul_of_nonneg_right a mpos,
    mul_le_mul_of_nonneg_right (major_card len) mpos]

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
