import SelfNormalized.Section835Center
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ}

def meanScale (B : ℝ) (x : Rows n p) (j : Fin p) :=
  (1+B^2)*((n:ℝ)+rawEnergy (centered x) j)

def meanBad (D B : ℝ) (x : Rows n p) : Set (Fin n → ℝ) :=
  {w | ∃ j, 6*√(D*meanScale B x j) ≤ |rawTotal (draw x w) j|}

theorem mean_all [NeZero n] (wt : boundedWeights ν B) (dp : 0 < D)
    (x : Rows n p) :
    (sample ν n).real (meanBad D B x) ≤ (p:ℝ)*(2*exp (-9*D)) := by
  have h (j : Fin p) : (sample ν n).real
      {w | 6*√(D*meanScale B x j) ≤ |rawTotal (draw x w) j|} ≤ 2*exp (-9*D) := by
    let f := fun i (z : ℝ) => z*centered x i j
    let b := fun i => B*|centered x i j|
    have fm (i) : Measurable (f i) := by unfold f; fun_prop
    have fb (i) : ∀ᵐ z ∂(ν:Measure ℝ), |f i z| ≤ b i := by
      filter_upwards [wt.2.2] with z hz
      unfold f b
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    have fz (i) : (∫ z,f i z ∂(ν:Measure ℝ)) = 0 := by
      unfold f;rw [integral_mul_const,wt.1,zero_mul]
    have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have nn : 0 ≤ rawEnergy (centered x) j := sum_nonneg (fun _ _ => sq_nonneg _)
    have vp : 0 < meanScale B x j := by unfold meanScale; positivity
    have e : (∑ i,b i^2) = B^2*rawEnergy (centered x) j := by
      unfold b rawEnergy
      simp_rw [mul_pow,sq_abs,←mul_sum]
    have cap : (∑ i,b i^2) ≤ meanScale B x j := by
      unfold meanScale;rw [e];linarith only [nn,np,mul_nonneg (sq_nonneg B) np.le]
    exact product_tail ν f b fm fb fz vp cap dp
  unfold meanBad
  rw [Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun j _ => h j)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def meanCoef (B : ℝ) := 32*(36*(1+B^2))^2

theorem refit_center [NeZero n] {x : Rows n p} {w : Fin n → ℝ}
    (dp : 0 < D) (dn : D ≤ n) (good : w ∉ meanBad D B x) (j : Fin p) :
    (rawTotal (draw x w) j ^ 2/n)^2 ≤ meanCoef B*D*(n+rowFourth x j) := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : |rawTotal (draw x w) j| < 6*√(D*meanScale B x j) :=
    lt_of_not_ge (fun t => good ⟨j,t⟩)
  have vp : 0 ≤ meanScale B x j := by unfold meanScale rawEnergy; positivity
  have a := pow_le_pow_left₀ (abs_nonneg _) h.le 2
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at a
  have z : rawTotal (draw x w) j ^ 2 ≤ 36*(1+B^2)*D*(n+rawEnergy (centered x) j) :=
    a.trans_eq (by unfold meanScale;ring)
  have q := small_mean dp np dn z (energy_cs (centered x) j)
  unfold meanCoef
  exact q.trans ((mul_le_mul_of_nonneg_left
    (show (n:ℝ)+rowFourth (centered x) j ≤ 16*(n+rowFourth x j) by
      linarith only [np,center_power x j]) (by positivity)).trans_eq (by ring))

#print axioms refit_center
end OrdinaryWildThreeHalves.Calibration.Endpoints
