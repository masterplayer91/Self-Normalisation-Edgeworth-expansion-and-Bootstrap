import HD44.CubicScale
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

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

def chargeRate (B T : ℝ) := 2*slopeCost (T+B)*(T+2*T^2+(1+B))
def limit (B T : ℝ) := B + chargeRate B T + (B+8)

theorem limit_ge (bn : 0 ≤ B) (tn : 0 ≤ T) : B ≤ limit B T := by
  unfold limit chargeRate slopeCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

include sc loc ss std mom

theorem total_mgf (i k : Fin n) (z : Vec p × Vec p) (r : Fin d.count)
    (u : |t| = Dsize n p) :
    Mill.Z (indRows (tiltedRows P loc ss j i k z))
        (Mill.total (fun _ v => t*d.row n r v)) ≤
      exp ((n:ℝ) * (t*(∫ v,d.row n r v ∂(P:Measure (Vec p)))) + chargeRate B T * Dsize n p) := by
  let g := drift q s j i k z
  let f := fun v => t*d.row n r v
  let μ := (P:Measure (Vec p))
  let R := fun l => ∫ v, g l v ^2 ∂μ
  let W := ∫ v,f v ^ 2 ∂μ
  let C := 2*slopeCost (T+B)
  let L := fun l => t*(∫ v,d.row n r v ∂μ) + C*(R l+W)
  have tn := zero_le_one.trans loc.Ap
  have bn := zero_le_one.trans sc.one
  have cn : 0 ≤ C := by unfold C slopeCost;positivity
  have a (l : Fin n) : Mill.Z (tiltedRows P loc ss j i k z l : Measure (Vec p)) f ≤ exp (L l) := by
    have cap' (v : Vec p) : |t * d.row n r v| ≤ B := by rw [abs_mul,u];exact sc.bound r v
    have g₀ := drift_bd loc ss j i k z l
    have y := mgf_change P g₀.1 tn g₀.2 ((BD.const t).mul (bounded sc r)) cap' bn
    rw [integral_const_mul] at y
    exact y
  refine (prod_mgf (Y:=fun _ => f) _ a).trans (exp_le_exp.mpr ?_)
  have e : (∑ l,L l) = (n:ℝ)*(t*(∫ v,d.row n r v ∂μ)) + C*((∑ l,R l) + n*W) := by
    simp only [L,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [e]
  refine add_le_add le_rfl ?_
  have h : (∑ l,R l) + n*W ≤ (T+2*T^2+(1+B))*Dsize n p := by
    rw [add_mul]
    exact add_le_add (drift_sum loc ss std mom j i k z) (second_scaled sc loc r u)
  exact (mul_le_mul_of_nonneg_left h cn).trans_eq (mul_assoc _ _ _).symm

theorem one_side (i k : Fin n) (z : Vec p × Vec p) (r : Fin d.count) (a : ℝ) (u : |a| = 1) :
    (indRows (tiltedRows P loc ss j i k z)).real
      {x | limit B T ≤ a*d.value x r} ≤ exp (-(B+8)*Dsize n p) := by
  let D := Dsize n p
  have dp : 0 < D := zero_lt_one.trans_le size_lb
  have w : |D * a| = Dsize n p := by rw [abs_mul,u,mul_one,abs_of_pos dp]
  let R := ∫ v,d.row n r v ∂(P:Measure (Vec p))
  let y := (n:ℝ) * (D*a*R) + chargeRate B T * D
  have h := exponential_tail (tiltedRows P loc ss j i k z)
    (fun _ => (BD.const (D*a)).mul (bounded sc r))
    (total_mgf sc loc ss std mom i k z r w) (y + (B+8)*D)
  refine (measureReal_mono ?_).trans (h.trans_eq ?_)
  · intro x hx
    change limit B T ≤ a*(d.shift r+ ∑ l,d.row n r (x l)) at hx
    change y+(B+8)*D ≤ ∑ l,D*a*d.row n r (x l)
    rw [←mul_sum]
    have c : a*(d.shift r + n*R) ≤ B := by
      refine (le_abs_self _).trans ?_;rw [abs_mul,u,one_mul];exact sc.center r
    unfold y
    unfold limit at hx
    linarith only [mul_le_mul_of_nonneg_left hx dp.le,mul_le_mul_of_nonneg_left c dp.le]
  · change exp (y-(y+(B+8)*D)) = exp (-(B+8)*D)
    congr 1;ring

end Cubic
end Osc
end HD44.Six
