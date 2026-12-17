import HD44.CubicSplit
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

variable {E : Type*} [MeasurableSpace E] {f g : E → ℝ}
  {ν : Measure E} [IsProbabilityMeasure ν]

theorem mean_lower (m : BD g) : exp (∫ x,g x ∂ν) ≤ Mill.Z ν g := by
  let a := ∫ x,g x ∂ν
  have h := (m.int ν).sub (integrable_const a)
  have b := (h.add (integrable_const 1)).const_mul (exp a)
  have p : ∀ x, exp a * ((g x-a)+1) ≤ exp (g x) := by
    intro x
    exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_nonneg a)).trans_eq
      (by rw [←exp_add,add_sub_cancel])
  have u := integral_mono b (m.ex.int ν) p
  rw [integral_const_mul,integral_add' h (integrable_const _),
    integral_sub' (m.int ν) (integrable_const _)] at u
  simp only [integral_const,measureReal_univ_eq_one,one_smul,a,sub_self,zero_add,mul_one] at u
  exact u

def slopeCost (B : ℝ) := 1 + (1+exp B)*B

theorem mean_upper (m : BD g) (cap : ∀ x, |g x| ≤ B) :
    Mill.Z ν g ≤ exp ((∫ x,g x ∂ν) + slopeCost B * (∫ x,g x ^ 2 ∂ν)) := by
  have pt (x : E) : exp (g x) ≤ (1+g x) + slopeCost B*(g x)^2 := by
    have u := mul_le_mul_of_nonneg_left (cap x) (sq_nonneg (g x))
    rw [←sq_abs (g x)] at u
    have y := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+exp B)
    have z := third_exp (cap x)
    rw [←sq_abs (g x)] at z ⊢
    unfold slopeCost
    linarith only [z,y,sq_nonneg |g x|]
  have a := (integrable_const (1:ℝ)).add (m.int ν)
  have b := (m.sq.int ν).const_mul (slopeCost B)
  have z := integral_mono (m.ex.int ν) (a.add b) pt
  rw [integral_add' a b,integral_add' (integrable_const _) (m.int ν),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul] at z
  unfold Mill.Z
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [z]

theorem mgf_change (P : ProbabilityMeasure E) (mh : Measurable g)
    (hn : 0 ≤ T) (cap : ∀ x, |g x| ≤ T)
    (mf : BD f) (u : ∀ x, |f x| ≤ B) (bn : 0 ≤ B) :
    Mill.Z (rowTilt P g mh cap : Measure E) f ≤
      exp ((∫ x, f x ∂(P:Measure E)) + 2*slopeCost (T+B) *
        ((∫ x, g x^2 ∂(P:Measure E)) + ∫ x, f x^2 ∂(P:Measure E))) := by
  let μ := (P:Measure E)
  have mg : BD g := ⟨mh,T,hn,cap⟩
  have h := mean_lower (ν:=μ) mg
  have zp := (exp_pos _).trans_le h
  have a := mean_upper (ν:=μ) (mg.add mf) (B:=T+B)
    (fun x => (abs_add_le _ _).trans (add_le_add (cap x) (u x)))
  change (∫ x,exp (f x) ∂μ.tilted g) ≤ _
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,←Real.exp_add,integral_div]
  apply (div_le_iff₀ zp).mpr
  refine a.trans ((?_ : _ ≤ _ * exp (∫ x,g x ∂μ)).trans
    (mul_le_mul_of_nonneg_left h (exp_nonneg _)))
  rw [←exp_add,exp_le_exp,integral_add (mg.int μ) (mf.int μ)]
  have b := integral_mono ((mg.add mf).sq.int μ)
    (((mg.sq.int μ).add (mf.sq.int μ)).const_mul (2:ℝ))
    (show ∀ x, (g x+f x)^2 ≤ 2*(g x^2+f x^2) by intro x; nlinarith [sq_nonneg (g x-f x)])
  simp only [Pi.add_apply,integral_const_mul,integral_add (mg.sq.int μ) (mf.sq.int μ)] at b
  have cp : 0 ≤ slopeCost (T+B) := by unfold slopeCost;positivity
  unfold μ at *
  linarith only [mul_le_mul_of_nonneg_left b cp]

end Osc
end HD44.Six
