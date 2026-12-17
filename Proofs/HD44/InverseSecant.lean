import HD44.OddRank
import HD44.Cut44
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

variable {D : Rows m p} [NeZero m]

theorem exact_secant_at (g : Winner.Gate D q η T) (st : s ≤ t)
    (lo : η/4 ≤ cubeRank D s) (hi : cubeRank D t ≤ 1-η/4) (n : ℕ) :
    q*(t-s) ≤ Winner.inverseCost η T * (cdfAt n D t - cdfAt n D s) := by
  refine (g.secant st lo hi).trans
    (mul_le_mul_of_nonneg_left ?_ (Winner.inv_pos g.ep g.tp).le)
  rw [cdfAt,cdfAt,odd_identity g.safeX _ (odd_order n p),odd_identity g.safeX _ (odd_order n p)]
  linarith only [missed_anti D st (order n p)]

theorem inverse_stability (g : Winner.Gate D q η T) (size : δ ≤ η/4)
    (bound : ∀ s, q ≤ s → |cubeRank D s - cdfAt n D s| ≤ δ)
    (qs : q ≤ s) (qt : q ≤ t) (ps : padded η (cdfAt n D s))
    (pt : padded η (cdfAt n D t)) :
    q*|t-s| ≤ Winner.inverseCost η T * |cdfAt n D t - cdfAt n D s| := by
  have cent (v) (qv : q ≤ v) (pv : padded η (cdfAt n D v)) :
      Winner.central η (cubeRank D v) := by
    obtain ⟨l,u⟩ := abs_le.mp (bound v qv)
    exact ⟨by linarith only [l,size,pv.1],by linarith only [u,size,pv.2]⟩
  have ip := (Winner.inv_pos g.ep g.tp).le
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (exact_secant_at g h (cent s qs ps).1 (cent t qt pt).2 n).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) ip)
  rw [abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (cdfAt n D t)]
  exact (exact_secant_at g h (cent t qt pt).1 (cent s qs ps).2 n).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) ip)

theorem cut_stability (g : Winner.Gate D q η T) (size : δ ≤ η/4)
    (bound : ∀ s, q ≤ s → |cubeRank D s - cdfAt n D s| ≤ δ)
    (pa : padded η a) (pb : padded η b) :
    q*|cut n D q b - cut n D q a| ≤ Winner.inverseCost η T * |b-a| := by
  obtain ⟨qa,ea⟩ := cut_of_gate g size bound pa
  obtain ⟨qb,eb⟩ := cut_of_gate g size bound pb
  simpa only [ea,eb] using inverse_stability g size bound qa qb
    (by rwa [ea]) (by rwa [eb])

theorem Control.unique (ctrl : Control Y q η T δ) (pa : padded η a)
    (hs : IsRoot Y q a s) : s = cut n Y q a := by
  obtain ⟨l,h⟩ := cut_of_gate (n:=n) ctrl.gate ctrl.size ctrl.bound pa
  have e : cdfAt n Y s = a := hs.2
  have b := inverse_stability (n:=n) ctrl.gate ctrl.size ctrl.bound l hs.1
    (by rwa [h]) (by rwa [e])
  rw [h,e,sub_self,abs_zero,mul_zero] at b
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right b ctrl.gate.qp))

theorem Control.old_root (ctrl : Control Y q η T δ) (pa : padded η a) :
    root Y q a = cut n Y q a := ctrl.unique pa (ctrl.root_spec pa)

theorem Control.lipschitz (ctrl : Control Y q η T δ) (pa : padded η a) (pb : padded η b) :
    q*|cut n Y q b - cut n Y q a| ≤ Winner.inverseCost η T * |b-a| :=
  cut_stability ctrl.gate ctrl.size ctrl.bound pa pb

theorem Control.cut_lt (ctrl : Control Y q η T δ) (pa : padded η a)
    (qs : q ≤ s) : cut n Y q a < s ↔ a < sparse Y s := by
  have eq := (ctrl.cut_spec pa).2
  constructor
  · intro h
    have le := (le_of_eq eq.symm).trans (sparse_mono ctrl.gate.safeX h.le)
    exact lt_of_le_of_ne le (fun e => h.ne (ctrl.unique pa ⟨qs,e.symm⟩).symm)
  · intro h
    exact lt_of_not_ge fun le => (not_lt.mpr ((sparse_mono ctrl.gate.safeX le).trans eq.le)) h

end SparseRank
end Counts
end HD44.Six
