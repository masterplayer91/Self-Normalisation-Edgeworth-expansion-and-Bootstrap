import HD44.RBlockCostsWords
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)}

open scoped ContDiff
open Steps Tilt.Jet
variable {g : Spec p → ℝ} {z : Spec p}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {a u : ℝ} {r : Fin p} {J : Coord p → ℝ} {nn : ∀ i,0 ≤ J i}

theorem pulse_sum_nn (ha : 0 ≤ a) (I : Finset (Fin p)) (r : Fin p) :
    0 ≤ ∑ j ∈ I, pulse r a j :=
  sum_nonneg fun j _ => by unfold pulse;split;exact ha;exact le_rfl

theorem active_mark (ha : 0 ≤ a) (r : Fin p) (i : Coord p) (hi : i ∈ I ×ˢ I) :
    marking covar r a i ≤ 4 * ∑ j ∈ I, pulse r a j := by
  have lab : ∀ k : Fin 4, (covar i).lab k ∈ I := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    intro k
    fin_cases k
    · exact h₁
    · exact h₂
    · exact h₁
    · exact h₂
  rw [marking,mul_sum]
  calc
    _ ≤ ∑ _k : Fin 4, ∑ j ∈ I,pulse r a j := by
      apply sum_le_sum
      intro k _
      have e := single_le_sum (s:=I) (f:=pulse r a)
        (fun j _ => by unfold pulse;split;exact ha;exact le_rfl) (lab k)
      simpa only [pulse,mul_ite,mul_one,mul_zero] using e
    _ = _ := by simp

theorem Restricted.local_mark (hg : Restricted I g) (q : ℝ) (r : Fin p) (ha : 0 ≤ a) :
    (frame q (marking covar r a) (marking_nn covar r ha)).Local
      (4 * ∑ j ∈ I,pulse r a j) g := by
  rintro (_|i)
  · exact Or.inl (mul_nonneg (by norm_num) (pulse_sum_nn ha I r))
  by_cases hi : i ∈ I ×ˢ I
  · exact Or.inl (active_mark ha r i hi)
  · exact Or.inr (hg i hi)

theorem horizontal_branch
    (d : Frame (Option (Coord p)) (Spec p))
    (axis : d.axis = (frame q J nn).axis)
    (cn : 0 ≤ C) (mark : d.Local C g)
    (step : ∀ i : Coord p,d.cost z k false (along (basisVec i,(0:ℝ)) g) ≤ H)
    (locality : Restricted I g) (hn : 0 ≤ H) :
    markedHorizontal d z k g ≤ (I.card:ℝ)^2 * ((1 + ((k:ℝ)+1)*C) * H) := by
  apply restricted_sum
  · intro i
    rcases mark (some i) with m|m
    · have e := d.mark_bound z cn (d.local_along mark (d.axis (some i))) k
      have m' := mul_le_mul_of_nonneg_right m (d.pos z k false (along (d.axis (some i)) g))
      have st : d.cost z k false (along (d.axis (some i)) g) ≤ H := by rw [axis];exact step i
      refine (add_le_add e m').trans ?_
      rw [←add_mul,show 1+(k:ℝ)*C+C = 1+((k:ℝ)+1)*C by ring]
      exact mul_le_mul_of_nonneg_left st (by positivity)
    · rw [Frame.vanish m,d.zero_cost,d.zero_cost,mul_zero,add_zero]
      positivity
  · intro i hi
    have e : along (d.axis (some i)) g = fun _ => 0 := by
      rw [axis]
      exact locality.vanish i hi
    rw [e,d.zero_cost,d.zero_cost,mul_zero,add_zero]

end HD44.Six.Counts.SparseRank.TrialPoly
