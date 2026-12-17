import SelfNormalized.Section835Bias
import SelfNormalized.Section835Refit
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {M : ℝ} {x y : Rows n p} {w : Fin n → ℝ}

def refitBias (M B : ℝ) := 2*(nextBias B (baseBias M) + meanCoef B)

theorem refit_bias [NeZero n] (mn : 0 ≤ M) (dp : 0 < D) (dn : D ≤ n)
    (good : x ∉ originalBad M D) (sc : w ∉ scatterBad D B x) (me : w ∉ meanBad D B x)
    (j : Fin p) :
    D^2*(scatterMean (draw x w) j-1)^2 ≤ refitBias M B*colRisk D x j := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have a := (twice_bound (x:=x) j dp (Or.inl rfl) sc).trans
    (price_bias dp.le j (orig_bias mn dp dn good j))
  have id : rawEnergy (draw x w) j-n = n*(squares x w j-1) := by
    unfold squares rawEnergy
    rw [←sum_div,mul_sub,mul_div_cancel₀ _ np.ne',mul_one]
  have z := bias_bound (D:=D) (draw x w) j (le_refl _) (refit_center dp dn me j)
  rw [id] at z
  refine z.trans ?_
  calc
    _ = 2*(D^2*(squares x w j-1)^2 + meanCoef B*colRisk D x j) := by
      unfold colRisk
      field_simp
      <;> ring
    _ ≤ 2*(nextBias B (baseBias M)*colRisk D x j + meanCoef B*colRisk D x j) :=
      mul_le_mul_of_nonneg_left (add_le_add a le_rfl) (by norm_num)
    _ = _ := by unfold refitBias; ring

def jointCoef (M B : ℝ) := max (nextBias B (baseBias M)) (nextBias B (refitBias M B))

def admissibleFit (x y : Rows n p) (D B : ℝ) :=
  y = x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ w ∉ scatterBad D B x ∧ w ∉ meanBad D B x ∧ y = draw x w

theorem admissibleFit.fits (fit : admissibleFit x y D B) :
    y=x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ y=draw x w := by
  rcases fit with e|⟨w,h,_,_,e⟩
  · exact Or.inl e
  exact Or.inr ⟨w,h,e⟩

theorem simultaneous_bias [NeZero n] (mn : 0 ≤ M) (dp : 0 < D) (dn : D ≤ n)
    (good : x ∉ originalBad M D) (fit : admissibleFit x y D B) (j : Fin p) :
    scatterRisk x y D B j ≤ jointCoef M B*colRisk D x j := by
  have rp : 0 ≤ colRisk D x j := by unfold colRisk rowFourth; positivity
  rcases fit with rfl|⟨w,_,sc,me,rfl⟩
  · exact (price_bias dp.le j (orig_bias mn dp dn good j)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) rp)
  exact (price_bias dp.le j (refit_bias mn dp dn good sc me j)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) rp)

theorem simultaneous_squares [NeZero n] (mn : 0 ≤ M) (dp : 0 < D) (dn : D ≤ n)
    (good : x ∉ originalBad M D) (fit : admissibleFit x y D B)
    (ok : w ∉ scatterBad D B y) (j : Fin p) :
    D^2*(squares y w j - 1)^2 ≤ jointCoef M B*colRisk D x j :=
  (twice_bound j dp fit.fits ok).trans (simultaneous_bias mn dp dn good fit j)
#print axioms simultaneous_squares
end OrdinaryWildThreeHalves.Calibration.Endpoints
