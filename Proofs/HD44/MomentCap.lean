import HD44.JetBounds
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

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

open Correction
theorem full_scale (rs : goalRate n p < 1) : Location n p (2*√(Dsize n p)) 4 := by
  have dl := size_lb (n:=n) (p:=p)
  have dp := zero_lt_one.trans_le dl
  have sp : 1 ≤ √(Dsize n p) := by simpa using Real.sqrt_le_sqrt dl
  have sq : (2*√(Dsize n p))^2 = 4*Dsize n p := by
    rw [mul_pow,Real.sq_sqrt dp.le];ring
  refine ⟨by norm_num,by positivity,sq.le,?_,rs.le⟩
  rw [sq,←mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*√(Dsize n p))]
  have b := mul_le_mul_of_nonneg_right (pdim (n:=n) (p:=p))
    (Real.exp_nonneg (-(4*Dsize n p)/2))
  rw [←exp_add] at b
  exact b.trans ((Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith))

theorem fourth_uniform (r : Regime n p M κ) (design : Mill.design P M Y) (j : Fin p) :
    Dsize n p * (∑ i, Correction.z Y j i ^4) ≤ 2*(4+2*M) := by
  have eq (i : Fin n) : Mill.mult (2*√(Dsize n p)) Y j i = 2*Correction.z Y j i := by
    unfold Mill.mult amp Correction.z mu
    rw [Real.sqrt_div (zero_le_one.trans (size_lb (n:=n) (p:=p)))]
    ring
  have u := fourth_scaled (full_scale r.small) design r.large r.small j
  simp only [eq,mul_pow,←mul_sum] at u
  linarith only [u]

theorem vfour_uniform (r : Regime n p M κ) (design : Mill.design P M Y) (i j k l : Fin p) :
    Dsize n p * |v4 Y i j k l| ≤ 8*(4+2*M) := by
  have d := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have f := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) fun u _ => abs4 (Correction.z Y i u)
      (Correction.z Y j u) (Correction.z Y k u) (Correction.z Y l u))
  simp only [sum_add_distrib] at f
  unfold v4
  linarith only [mul_le_mul_of_nonneg_left f d,fourth_uniform r design i,
    fourth_uniform r design j,fourth_uniform r design k,fourth_uniform r design l]

theorem vthree_uniform (r : Regime n p M κ) (design : Mill.design P M Y)
    (e : Energy Y) (i j k : Fin p) : v3 Y i j k ^ 2 ≤ 16*(4+2*M) := by
  have h := (sum_mul_sq_le_sq_mul_sq univ (Correction.z Y i)
    (fun u => Correction.z Y j u * Correction.z Y k u)).trans
    (mul_le_mul_of_nonneg_right (e i) (sum_nonneg fun u _ => sq_nonneg _))
  have f : (∑ u,(Correction.z Y j u*Correction.z Y k u)^2) = v4 Y j j k k := by
    apply sum_congr rfl;intro u _;ring
  rw [f] at h
  unfold v3
  linarith only [h,vfour_uniform r design j j k k,
    mul_le_mul_of_nonneg_left (le_abs_self (v4 Y j j k k)) (zero_le_one.trans (size_lb (n:=n) (p:=p)))]

def amplitude (M : ℝ) := 16*(4+2*M)

theorem amplitude_bound (mn : 0 ≤ M) (r : Regime n p M κ)
    (design : Mill.design P M Y) (e : Energy Y) (t : Term p) :
    |value Y t| ≤ amplitude M := by
  cases t with
  | single i j k l =>
    refine (le_mul_of_one_le_left (abs_nonneg _) (size_lb (n:=n) (p:=p))).trans ?_
    exact (vfour_uniform r design i j k l).trans (by unfold amplitude;linarith)
  | paired i j k l u v =>
    rw [value,abs_mul]
    unfold amplitude
    nlinarith only [vthree_uniform r design e i j k,vthree_uniform r design e l u v,
      sq_nonneg (|v3 Y i j k|-|v3 Y l u v|),sq_abs (v3 Y i j k),sq_abs (v3 Y l u v)]

def blockScale (Y : Rows n p) (I : Finset (Fin p)) :=
  min 1 (∑ j ∈ I, √(columnCost Y j))

theorem scaled_amplitude (mn : 0 ≤ M) (r : Regime n p M κ)
    (design : Mill.design P M Y) (e : Energy Y) (t : Term p)
    (sub : ∀ l, labels t l ∈ I) :
    |value Y t| ≤ amplitude M * blockScale Y I := by
  let s := ∑ j ∈ I, √(columnCost Y j)
  have sn : 0 ≤ s := sum_nonneg fun _ _ => sqrt_nonneg _
  have per (l : Fin 4) : columnCost Y (labels t l) ≤ s^2 := by
    have u : √(columnCost Y (labels t l)) ≤ s :=
      single_le_sum (f:=fun j => √(columnCost Y j)) (fun j _ => sqrt_nonneg _) (sub l)
    simpa only [Real.sq_sqrt (cc_nn _ _)] using pow_le_pow_left₀ (sqrt_nonneg _) u 2
  have d := sum_le_sum (s:=univ) fun l _ => per l
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at d
  have a : 6 ≤ amplitude M := by unfold amplitude;linarith
  rw [blockScale,mul_min_of_nonneg _ _ (by linarith : 0 ≤ amplitude M),mul_one]
  apply le_min (amplitude_bound mn r design e t)
  refine le_trans (b:=6*s) ?_ (mul_le_mul_of_nonneg_right a sn)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [d,mixed_sq e t,sq_nonneg s]

end SparseRank
end Counts
end HD44.Six
