import Wild45.Stability
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/-- Uniform in the position of the exceptional row. The only term without
an explicit n denominator is a deterministic Gaussian boundary mass. -/
theorem score_difference (R : Rule) (u t : ℝ) (dp : 0 < d) (i : Fin n) :
    |signedMass (amplitude u n) {x | score R x ≤ t} i - reference R u t| ≤
      N01.real (stable R u t d)ᶜ + ((2*m4 + 8*u^2)/d^2)/n := by
  let Y := gaussianColumn n
  let E := spike (amplitude u n) i ⁻¹' {x | score R x ≤ t}
  let A := numer (n:=n) ⁻¹' {z | atVar R u z ≤ t}
  let B := numer (n:=n) ⁻¹' (stable R u t d)ᶜ
  let C := {z | d ≤ |scatter z i u - (1+u^2)|}
  have mp := num_law (Nat.zero_lt_of_lt i.isLt)
  have eA : Y.real A = reference R u t := by
    rw [reference_eq]
    exact mp.measureReal_preimage
      (measurableSet_le (atVar_cont R u).measurable measurable_const).nullMeasurableSet
  have eB : Y.real B = N01.real (stable R u t d)ᶜ :=
    mp.measureReal_preimage (show MeasurableSet (stable R u t d)ᶜ from
      isOpen_interior.measurableSet.compl).nullMeasurableSet
  have agree (z : Fin n → ℝ) (hz : z ∉ B ∪ C) : z ∈ E ↔ z ∈ A := by
    have ok : numer z ∈ stable R u t d := not_not.mp (fun h => hz (Or.inl h))
    have close : |scatter z i u - (1+u^2)| < d := lt_of_not_ge (fun h => hz (Or.inr h))
    change score R (spike (amplitude u n) i z) ≤ t ↔ atVar R u (numer z) ≤ t
    rw [score_identity]
    exact interior_subset ok _ close
  have ea : E ⊆ A ∪ (B ∪ C) := fun z h => or_iff_not_imp_right.mpr fun w => (agree z w).mp h
  have ae : A ⊆ E ∪ (B ∪ C) := fun z h => or_iff_not_imp_right.mpr fun w => (agree z w).mpr h
  have le := (measureReal_mono (μ:=Y) ea).trans (measureReal_union_le _ _)
  have ge := (measureReal_mono (μ:=Y) ae).trans (measureReal_union_le _ _)
  have ub : Y.real (B ∪ C) ≤ N01.real (stable R u t d)ᶜ + ((2*m4 + 8*u^2)/d^2)/n :=
    (measureReal_union_le _ _).trans (add_le_add eB.le (scatter_tail i u dp))
  change |Y.real E - reference R u t| ≤ _
  rw [←eA]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem avg_difference (R : Rule) (u t : ℝ) (dp : 0 < d) (np : 0 < n) :
    |probScore R u t n - reference R u t| ≤
      N01.real (stable R u t d)ᶜ + ((2*m4 + 8*u^2)/d^2)/n := by
  have np' : 0 < (n:ℝ) := by positivity
  let g := fun i : Fin n => signedMass (amplitude u n) {x | score R x ≤ t} i
  let y := reference R u t
  have e : probScore R u t n - reference R u t = (∑ i, (g i - y)) / (n:ℝ) := by
    rw [sum_sub_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ np'.ne']
    rfl
  rw [e,abs_div,abs_of_pos np']
  apply (div_le_iff₀ np').mpr
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (s:=univ) (fun i _ => score_difference R u t dp i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem score_limit (R : Rule) (u t : ℝ) :
    Tendsto (probScore R u t) atTop (𝓝 (reference R u t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨d,dp,hb⟩ := (hx.and
    ((boundary_mass R u t).eventually (gt_mem_nhds (half_pos hp)))).exists
  have dd : 0 < d := dp
  have hz : Tendsto (fun n : ℕ => ((2*m4+8*u^2)/d^2)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),hz.eventually (gt_mem_nhds (half_pos hp))]
    with n np hn
  rw [Real.dist_eq]
  exact (avg_difference R u t dd np).trans_lt (by linarith)

end Wild45
#print axioms Wild45.score_limit
