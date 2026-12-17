import SelfNormalized.Section837Hermite
import SelfNormalized.Section837Power
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open EvenFit
variable {i j m : ℕ}
variable {u v w : Fin p → ℝ}
variable {G : Fin k → Fin p → ℝ} {Δ : Table k}
variable {J : Fin k → Fin p} {x : Rows n p}

theorem deg_one (a : Fin p) : ∑ i, fitIndex a i = 1 := by simp [fitIndex]

theorem herm_bound (mc : momentCost ≤ R) (f : Fin p → ℕ) (h : ∑ i,f i ≤ 3) :
    Sq (fitStd p) (fitHerm f) (R^3) :=
  (hermite_sq f h).mono (pow_le_pow_left₀ (zero_le_one.trans momentCost_one) mc _)

theorem linear_bound (mc : momentCost ≤ R) (pp : (p:ℝ) ≤ R)
    (h : ∀ a, Mag R i (u a)) :
    Sq (fitStd p) (fitLinear u) (R^(1+(i+3))) := by
  exact sq_sum pp fun a =>
    (herm_bound mc (fitIndex a) (by rw [deg_one];decide)).scale (h a)

theorem quadratic_bound (mc : momentCost ≤ R) (pp : (p:ℝ) ≤ R)
    (h : ∀ a, Mag R i (u a)) (g : ∀ a, Mag R j (v a)) :
    Sq (fitStd p) (fitQuadratic u v) (R^(1+(1+((i+j)+3)))) := by
  exact sq_sum pp fun a => sq_sum pp fun b =>
    (herm_bound mc (fitIndex a + fitIndex b) (by
      simp only [Pi.add_apply,sum_add_distrib,deg_one];decide)).scale ((h a).times (g b))

theorem cubic_bound (mc : momentCost ≤ R) (pp : (p:ℝ) ≤ R)
    (h : ∀ a, Mag R i (u a)) :
    Sq (fitStd p) (One.fitCubic u u u) (R^(1+(1+(1+(((i+i)+i)+3))))) := by
  exact sq_sum pp fun a => sq_sum pp fun b => sq_sum pp fun c =>
    (herm_bound mc (fitIndex a + fitIndex b + fitIndex c) (by
      simp only [Pi.add_apply,sum_add_distrib,deg_one];decide)).scale
      (((h a).times (h b)).times (h c))

theorem directed (kk : (k:ℝ) ≤ R) (hg : ∀ a b,Mag R i (G a b))
    {f : Fin k → ℝ} (hf : ∀ a,Mag R j (f a)) :
    ∀ b, Mag R (1+(j+i)) (One.fitDirection G f b) :=
  fun b => mag_sum (fun a => (hf a).times (hg a b)) kk
#print axioms cubic_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
