import HD44.GaussMargin
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

def massCost (T κ : ℝ) := 3*(T + (2+4*dens0)^2 + 1) / κ

theorem massCost_nn (hp : 0 ≤ T) (kp : 0 ≤ κ) : 0 ≤ massCost T κ := by
  unfold massCost; positivity

theorem margin_cost (loc : Location n p q T) (kp : 0 < κ) :
    (q + margin n p + 1)^2 ≤ κ * (massCost T κ * Dsize n p) := by
  have z := size_lb (n:=n) (p:=p)
  have m : (margin n p)^2 = (2+4*dens0)^2 * Dsize n p := by
    rw [margin,mul_pow,sq_sqrt (by linarith : 0 ≤ Dsize n p)]
  rw [←mul_assoc,massCost,mul_div_cancel₀ _ kp.ne']
  nlinarith [loc.up,sq_nonneg (q-margin n p),sq_nonneg (margin n p-1),sq_nonneg (q-1)]

theorem mass_lower (std : standardRows P) (sp : spectralBounds P κ K)
    (kp : 0 < κ) (fac : Factor P F) (loc : Location n p q T)
    (σ : Vec p) (sg : ∀ j ∈ I, |σ j| = 1) :
    exp (-(massCost T κ * ((I.card:ℝ)*Dsize n p)))/4 ≤
    (freq p).real (orthant F q I σ) := by
  let y : Vec p := fun j => if j ∈ I then σ j*(q + margin n p + 1) else 0
  obtain ⟨v,ve,vu⟩ := lift sp kp fac y
  have eq : dot y y = (I.card:ℝ) * (q + margin n p + 1)^2 := by
    have e (j : Fin p) : y j*y j = if j ∈ I then (q + margin n p + 1)^2 else 0 := by
      by_cases hj : j ∈ I
      · simp only [y,if_pos hj,←sq,mul_pow,←sq_abs (σ j),sg j hj,one_pow,one_mul]
      · simp [y,hj]
    simp [dot,e,sum_ite_mem]
  rw [eq] at vu
  have up : dot v v ≤ massCost T κ * ((I.card:ℝ)*Dsize n p) := by
    apply le_of_mul_le_mul_left _ kp
    exact vu.trans ((mul_le_mul_of_nonneg_left (margin_cost loc kp) (Nat.cast_nonneg I.card)).trans_eq
      (by ring))
  apply le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg up)) (by norm_num))
  apply shift_lower (orthant_meas _ _ _ _) v
  refine (bulk (n:=n) std fac).trans (measureReal_mono ?_)
  intro g hg j hj
  rw [mulVec_add,ve,Pi.add_apply]
  have a : σ j ^ 2 = 1 := by rw [←sq_abs,sg j hj,one_pow]
  have r : |σ j * F.mulVec g j| ≤ margin n p := by
    rw [abs_mul,sg j hj,one_mul];exact hg j
  dsimp only [y];rw [if_pos hj]
  nlinarith only [(abs_le.mp r).1,congrArg (fun u => u*(q+margin n p+1)) a]

end Counts
end HD44.Six
