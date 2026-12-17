import HD44.XHDual
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

variable [NeZero n] {G : ι → Ω → ℂ}
variable [IsProbabilityMeasure μ]

/-- Apply Cauchy integration to the defect on a small polydisc, and to the
quadratic row power on a larger polydisc. -/
theorem high_marks (hf : Bdd f) (hg : ∀ i,Bdd (G i)) (ap : 1/2 ≤ A)
    (a : ‖∫ x,f x ∂μ‖ ≤ A) (rp : 0 < R) (xp : 0 < X) (ln : 0 ≤ L)
    (h : Valid μ n f G R X L) (hr : 4 ≤ Fintype.card ι) :
    ‖∫ x,numerator n f x * ∏ j,slot n G j x ∂iid μ n‖ ≤
      A^n * exp (4+2*L) * (3*X^4) / R^Fintype.card ι := by
  have an : 0 ≤ A := by linarith
  have nf : Bdd (numerator n f) :=
    Bdd.prod (h:=fun (i : Fin n) (x : Fin n → Ω) => f (x i))
      (fun i => hf.comp (measurable_pi_apply i)) univ
  have mg (j) : Bdd (slot n G j) :=
    Bdd.sum (h:=fun (i : Fin n) (x : Fin n → Ω) => G j (x i))
      (fun i => (hg j).comp (measurable_pi_apply i)) univ
  have e₁ := exp_le_exp.mpr (show 2*L ≤ 4+2*L by linarith)
  have e₂ := exp_le_exp.mpr (show 4 ≤ 4+2*L by linarith)
  by_cases xu : X ≤ 1
  · refine le_trans (extract (μ:=iid μ n) nf mg ((quad_smooth μ hf hg).pow n) rp
      (div_pos rp xp) (B:=A^n * exp (2*L) * (2*X^4)) ?_ (quad_large hf hg ap a xp h)) ?_
    · intro z hz
      rw [iid_factor]
      obtain ⟨hx,hy⟩ := both_small a h z hz
      exact power_diff ap ln hx hy (h z hz).2.2.1
    · rw [div_pow,div_div_eq_mul_div,←add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have t := pow_le_pow_of_le_one xp.le xu hr
      calc
        _ ≤ A^n*exp (4+2*L)*(2*X^4) + A^n*exp (4+2*L)*X^4 :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left e₁ (by positivity)) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left e₂ (by positivity)) t
              (by positivity) (by positivity))
        _ = _ := by ring
  · have hu : 1 ≤ 3*X^4 := by linarith only [one_le_pow₀ (le_of_not_ge xu) (n:=4)]
    refine le_trans (MarkLF.extract (μ:=iid μ n) nf mg rp univ (B:=A^n * exp (2*L)) ?_) ?_
    · intro z hz
      rw [iid_factor]
      exact power ap ln (both_small a h z hz).1
    · rw [card_univ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left e₁ (by positivity))
        (le_mul_of_one_le_right (by positivity) hu)

end High
end HD44.Six.Counts.SparseRank.Pop
