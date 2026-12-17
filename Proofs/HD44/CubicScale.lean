import HD44.DriftSecond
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

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

/-- Bounds on the individual affine functionals. All integrals here
are for one original, untilted observation. -/
structure Scale (n : ℕ) (P : RowLaw p) (j : Fin p) (B : ℝ) : Prop where
  one : 1 ≤ B
  ad : d.admissible n j B
  number : (d.count:ℝ) ≤ exp (B*Dsize n p)
  center : ∀ r, |d.shift r + n*(∫ v,d.row n r v ∂(P:Measure (Vec p)))| ≤ B
  bound : ∀ r v, Dsize n p * |d.row n r v| ≤ B
  moment : ∀ r, (∫ v,|d.row n r v|^3 ∂(P:Measure (Vec p))) ≤ B * (mu n p ^ 2)^3

variable {d} (sc : d.Scale n P j B)
include sc

theorem cap (r : Fin d.count) (v : Vec p) : |d.row n r v| ≤ B :=
  (le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (sc.bound r v)

theorem bounded (r : Fin d.count) : BD (d.row n r) :=
  ⟨d.row_m n r,B,zero_le_one.trans sc.one,cap sc r⟩

theorem bounded3 (r : Fin d.count) : BD (fun v => |d.row n r v|^3) := by
  have h := zero_le_one.trans sc.one
  refine ⟨(d.row_m n r).abs.pow_const _,B^3,by positivity,fun v => ?_⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ |d.row n r v|^3)]
  exact pow_le_pow_left₀ (abs_nonneg _) (cap sc r v) _

theorem second (r : Fin d.count) :
    (∫ v,d.row n r v ^2 ∂(P:Measure (Vec p))) ≤ (1+B)*(mu n p ^2)^2 := by
  let a := mu n p ^ 2
  have ap : 0 < a := pow_pos mu_pos 2
  have h (v : Vec p) : a * d.row n r v ^ 2 ≤ a^3 + |d.row n r v|^3 := by
    rw [←sq_abs]
    rcases le_total |d.row n r v| a with t|t
    · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) t 2) ap.le,
        show 0 ≤ |d.row n r v|^3 by positivity]
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg |d.row n r v|),pow_nonneg ap.le 3]
  have b := integral_mono (((bounded sc r).sq.int (P:Measure (Vec p))).const_mul a)
    ((integrable_const (a^3)).add ((bounded3 sc r).int _)) h
  rw [integral_const_mul,integral_add' (integrable_const _) ((bounded3 sc r).int _),
    integral_const,measureReal_univ_eq_one,one_smul] at b
  apply le_of_mul_le_mul_left _ ap
  unfold a at *
  linarith only [b,sc.moment r]

theorem second_scaled (loc : Location n p q T) (r : Fin d.count) (u : |t| = Dsize n p) :
    (n:ℝ)*(∫ v,(t*d.row n r v)^2 ∂(P:Measure (Vec p))) ≤ (1+B)*Dsize n p := by
  have bn := zero_le_one.trans sc.one
  simp only [mul_pow,integral_const_mul,←sq_abs t,u]
  have v := mul_le_mul_of_nonneg_left (second sc r)
    (by positivity : 0 ≤ (n:ℝ) * Dsize n p ^2)
  have g := mul_le_mul_of_nonneg_right (scale_second loc)
    (by positivity : 0 ≤ (n:ℝ)*(1+B)*mu n p ^2)
  linarith only [g,v,congrArg (fun x => (1+B)*x) (mu_sq (n:=n) (p:=p))]

end Cubic
end Osc
end HD44.Six
