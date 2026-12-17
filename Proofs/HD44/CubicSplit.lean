import HD44.CubicOffset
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

theorem moved_swap (fi : i ∉ S) (fk : k ∉ S) (H : ℝ) (z : Vec p × Vec p)
    (x y : Rows n p) (l : Fin n) (hl : l ∈ active (d.choices n S H) x) :
    d.moved (frozen i k z x) (frozen i k z (mix (d.choices n S H) x y)) l H := by
  have g := d.moving x H hl
  have a : l ≠ i := ne_of_mem_of_not_mem g fi
  have b : l ≠ k := ne_of_mem_of_not_mem g fk
  have hx := (active_mem x l).mp hl
  have hy := stays hx (y l)
  apply d.delta_cap
  · simpa [choices,g,frozen,update2,setAt,a,b] using hx
  · simp only [frozen,update2,setAt,a,b,if_false,mix]
    simpa only [choices,if_pos g] using hy

theorem splitCost_mono (cn : 0 ≤ C) {m m' : ℕ} (h : m ≤ m') :
    splitCost n p m C ≤ splitCost n p m' C := by
  have z : spanSize n p m ≤ spanSize n p m' :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg _)
  have y : 0 ≤ spanSize n p m := by unfold spanSize;positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ y z 2) (pow_le_pow_left₀ y z 3)) cn) (sqrt_nonneg _)

theorem expansion (ss : |s|=1) (fi : i ∉ S) (fk : k ∉ S) (bn : 0 ≤ B) (hn : 0 ≤ H)
    (ad : d.admissible n j B) (hx : d.base (frozen i k z x) B) (eq : F j = d.face) :
    Nonempty (Split (d.choices n S H) x (offset 1 s F j (frozen i k z))
      (1+3*B^4) (splitCost n p S.card (coeff B H))) := by
  let G := d.choices n S H
  let A := active G x
  let w := frozen i k z x
  let Y := fun y => frozen i k z (mix G x y)
  let e := (Fintype.equivFin (Tags A)).symm
  let α := d.slopeCoeff j s w
  have cn : 0 ≤ coeff B H := by unfold coeff;positivity
  obtain ⟨ax,ay⟩ := d.gradient_bound bn ad hx
  refine ⟨⟨d.phase j s w - (∑ l ∈ A,poly α (clip n (x l))),fun _ => α,
    fun _ _ => combined_mass ay ss,fun _ _ => combined_signal ax ss,
    Fintype.card (Tags A),fun r y => d.errorTerm w (Y y) (e r),
    fun r => allowance n p (coeff B H) (e r),fun r => labels (e r),
    fun r => rank_le _,?_,?_,?_,?_,?_,?_⟩⟩
  · intro r l hl y v
    apply d.unchanged
    intro h hh
    have ne : h ≠ l := ne_of_mem_of_not_mem hh hl
    simp [Y,frozen,update2,setAt,mix,ne]
  · intro r
    exact (d.error_m w (e r)).comp
      ((frozen_meas i k z).comp (mix_m (d.choices_m n S H) x))
  · intro r y
    exact d.error_le bn hn ad.1 hx (d.moved_swap fi fk H z x y) (e r)
  · intro r
    change 0 ≤ allowance n p (coeff B H) (e r)
    cases e r <;> simp only [allowance,Sum.elim_inl,Sum.elim_inr] <;>
      exact div_nonneg (mul_nonneg cn (by positivity)) (sqrt_nonneg _)
  · rw [e.sum_comp (fun r => allowance n p (coeff B H) r),sum_allow]
    exact splitCost_mono cn (card_le_card (d.moving x H))
  · intro y
    rw [e.sum_comp (fun r => d.errorTerm w (Y y) r),offset,one_mul,eq]
    exact d.phase_swap x y fi fk H z j s

end Cubic
end Osc
end HD44.Six
