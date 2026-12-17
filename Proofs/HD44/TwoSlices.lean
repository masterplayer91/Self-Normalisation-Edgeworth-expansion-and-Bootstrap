import HD44.FullTails
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open Wild45 (setAt setAt_meas)
variable {f : Rows n p → ℝ}

theorem refresh_bound (P : RowLaw p) {S : Set (Rows n p)}
    (m : MeasurableSet S) (i : Fin n)
    (h : ∀ y, (sample P n).real {x|setAt i x y ∈ S} ≤ b) :
    (sample P n).real S ≤ b := by
  have q := on_slice (refresh_mp (rep n P) i) (V:=fun _ => (1:ℝ))
    measurable_const (f:=fun _ => 1) (integrable_const _) (fun _ _ => rfl) m
    (b:=fun _ => b) (integrable_const _) (fun y => (mul_one _).le.trans (h y))
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one,integral_const,
    measureReal_univ_eq_one,one_smul] at q
  exact q

def TwoFixed (P : RowLaw p) (f : Rows n p → ℝ) (c L : ℝ) :=
  ∀ i j, i ≠ j → ∀ y t, goalRate n p ≤ t →
    (sample P n).real {x | f (update2 i j (x,y)) ≤ min c t} ≤ L*t/p

theorem no_freezing (mf : Measurable f) (two : TwoFixed P f c L)
    (r : goalRate n p < 1) : Thin P f c L := by
  have nz : 1 < n := by
    by_contra! h
    have hn : n = 1 := le_antisymm h (NeZero.pos n)
    have z := one_le_pow₀ (n:=6) (size_lb (n:=n) (p:=p))
    unfold goalRate at r
    rw [show (n:ℝ)=1 by exact_mod_cast hn,one_pow,div_one] at r
    exact (not_le.mpr r) z
  have one (i : Fin n) (y : Vec p) (t : ℝ) (ht : goalRate n p ≤ t) :
      (sample P n).real {x | f (setAt i x y) ≤ min c t} ≤ L*t/p := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr nz
    obtain ⟨j,ne⟩ := exists_ne i
    have m : Measurable (fun x : Rows n p => setAt i x y) :=
      (setAt_meas i).comp (measurable_id.prodMk measurable_const)
    exact refresh_bound P (measurableSet_le (mf.comp m) measurable_const) j
      (fun z => two j i ne (z,y) t ht)
  exact ⟨mf,fun t ht => refresh_bound P (measurableSet_le mf measurable_const)
    (0 : Fin n) (fun y => one 0 y t ht),one,two⟩

end Mill
end HD44.Six
