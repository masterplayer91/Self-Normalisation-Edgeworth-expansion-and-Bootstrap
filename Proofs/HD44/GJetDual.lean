import HD44.GJetLevel
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

def Dual (W : Weights p C) (I : Finset (Fin p)) (J : Fin p → ℝ) :=
  ∑ j, J j * influence W I j ≤ 1

theorem dual_single (t : Tuple p 4) (j : Fin p) :
    allocate (single4 t) j ≤ ∑ i, if t i = j then (1:ℝ) else 0 := by
  simp only [single4,allocate,labels,Fin.sum_univ_succ]
  simp

theorem dual_paired (t : Tuple p 6) (j : Fin p) :
    allocate (paired6 t) j ≤ ∑ i, if t i = j then (1:ℝ) else 0 := by
  have a (i : Fin 6) : 0 ≤ if t i = j then (1:ℝ) else 0 := by split <;> norm_num
  simp only [paired6,allocate,labels,Fin.sum_univ_succ]
  simp
  linarith only [a 0,a 3]

theorem dual_scalar {x u : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ H)
    (a : ∀ r : ℝ, 0 ≤ r → r*u ≤ 1 → r*x ≤ H) : x ≤ H*u := by
  rcases hu.eq_or_lt with he|hp
  · subst u
    rw [mul_zero]
    by_contra! hx
    have h := a ((H+1)/x) (by positivity) (by simp)
    rw [div_mul_cancel₀ _ hx.ne'] at h
    linarith
  · have h := a u⁻¹ (by positivity) (le_of_eq (inv_mul_cancel₀ hp.ne'))
    rwa [←div_eq_inv_mul,div_le_iff₀ hp] at h

theorem controlled_of_dual
    (charge : ∀ t j,allocate (τ t) j ≤ ∑ i, if t i = j then (1:ℝ) else 0)
    (test : ∀ J : Fin p → ℝ, (∀ j,0 ≤ J j) → Dual W I J →
      (∑ t,price J t * |c t|) ≤ H) : ControlledTensor W I H c τ := by
  have mass : ∑ t,|c t| ≤ H := by
    simpa [price] using test (fun _ => 0) (fun _ => le_rfl) (by simp [Dual])
  refine ⟨mass,fun j => dual_scalar ?_ ((sum_nonneg fun _ _ => abs_nonneg _).trans mass) ?_⟩
  · exact add_nonneg (W.nn _) (by split <;> norm_num)
  intro r hr hu
  let J := fun i => if i = j then r else 0
  have hj : ∀ i,0 ≤ J i := by intro i; unfold J; split; exact hr; exact le_rfl
  have h : Dual W I J := by simpa [Dual,J,ite_mul] using hu
  refine le_trans ?_ (test J hj h)
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm,mul_comm (|c t|)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (charge t j) hr).trans ?_
  unfold price
  apply le_add_of_nonneg_of_le zero_le_one
  simp only [J,mul_sum,mul_ite,mul_one,mul_zero,le_refl]

end HD44.Six.Counts.SparseRank.Tilt.Jet
