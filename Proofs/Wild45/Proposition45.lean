import Wild45.ScoreLimit
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/-- Convergence of the data-dependent cutoff. Consistency.lean proves this
for each method. The observed score convergence is in ScoreLimit.lean. -/
def CutoffConsistency (R : Rule) (η : ℝ) : Prop :=
  ∀ a ∈ Set.Ioo η (1-η), ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ u ∈ ({x,-x} : Set ℝ),
    ∀ δ : ℝ, 0 < δ → Tendsto (badCut R η a u δ) atTop (𝓝 0)

/-- The same class works simultaneously for all five methods. -/
structure ClassBounds (q : ℝ) : Prop where
  symmetric_laws : ∀ Q ∈ Family q, (scalar Q).map (fun z => -z) = scalar Q
  centered : ∀ Q ∈ Family q, Integrable (fun z => z) (scalar Q) ∧
    (∫ z, z ∂scalar Q) = 0
  variance : ∀ Q ∈ Family q, Integrable (fun z => z^2) (scalar Q) ∧
    (∫ z, z^2 ∂scalar Q) ∈ Set.Icc (1:ℝ) 2
  moments : ∀ Q ∈ Family q, Integrable (fun z => |z/sd Q|^q) (scalar Q) ∧
    M q Q ≤ (2:ℝ)^q*(gaussianAbsolute q+1)
  cramer : ∃ b : ℝ, 0 < b ∧ UniformGap q 2 b ∧ UniformGap q 3 b ∧ UniformGap q 4 b

theorem class_bounds (hq : 2 ≤ q) : ClassBounds q := by
  refine ⟨fun _ hQ => symmetric hQ,?_,?_,fun _ hQ => moment hq hQ,gaps hq⟩
  · rintro _ ⟨A,r,r1,_,r0,_,_,rfl⟩
    exact mean A r0 r1
  · rintro _ ⟨A,r,r1,a1,r0,_,hr,rfl⟩
    have hl : A^2 ≤ A^q := by simpa using Real.rpow_le_rpow_of_exponent_le a1 hq
    refine ⟨(second A r0 r1).1,?_⟩
    rw [(second A r0 r1).2]
    exact ⟨by linarith [mul_nonneg r0 (sq_nonneg A)],
      by linarith [mul_le_mul_of_nonneg_left hl r0]⟩

theorem separation_from_inputs (ep : 0 < η) (eu : η < 1/2) {R : Rule}
    (m : MomentData R) (c : CutoffConsistency R η) (e : LocalExpansion R η) :
    Separated R η := by
  obtain ⟨a,ha,apart⟩ := distinct_limit ep eu m e
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,ne,con⟩ := (pos.and
    (apart.and (c a ha))).exists
  have hi := Set.Ioo_subset_Icc_self ha
  have B (u : ℝ) (hu : u ∈ ({x,-x} : Set ℝ)) : Boundary R η a u :=
    ⟨score_limit R u,con u hu,(continuous_ref R u).continuousAt⟩
  have l := ((signed_limit (B x (by simp))).add
    (signed_limit (B (-x) (by simp)))).div_const 2
  refine separated_of_limit (R:=R) hi (show 0 < x from hx) ?_ ne
  exact l.congr (fun n => (sign_average R ep eu hi x n).symm)

/-- Reduction for Proposition 4.5 at the fixed dimension p = 1.
Consistency.lean supplies c, Ordinary.lean and TwoRuns.lean supply e,
and Laws.lean checks the two-run moments. Scalar.lean assembles the proof. -/
theorem proposition_4_5_reduction (hq : q ∈ Set.Icc (3:ℝ) 6)
    (ep : 0 < η) (eu : η < 1/2) {R : Rule}
    (m : MomentData R) (c : CutoffConsistency R η) (e : LocalExpansion R η) :
    ClassBounds q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n:ℝ)^((1:ℝ)-q/2) ≤
        sSup ((fun Q => sSup ((fun a => |(sample Q n).real (event R η a n) - a|)
          '' Set.Icc η (1-η))) '' Family q) :=
  ⟨class_bounds (by linarith [hq.1]), lower_of_separated (by linarith [hq.1]) ep eu
    (separation_from_inputs ep eu m c e)⟩

end Wild45
#print axioms Wild45.class_bounds
#print axioms Wild45.proposition_4_5_reduction
