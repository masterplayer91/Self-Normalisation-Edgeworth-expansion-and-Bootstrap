import SelfNormalized.Section836Calibration
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
open Base
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {Q : ProbabilityMeasure (Fin p → ℝ)}
variable {F : Matrix (Fin p) (Fin p) ℝ}
variable {b f h a q c l u e T U R r₀ C₀ : ℝ}
variable {N : (Fin n → ℝ) → ℝ}
variable {g : (Fin p → ℝ) → ℝ} {V : ℝ}
variable [NeZero n] [NeZero p]
variable (law : dataClass Q M κ K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl Q i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lo : η ≤ gaussianMaxCDF F s) (hi : gaussianMaxCDF F s ≤ 1-η)
    (short : s-l ≤ c/√(logSize 1 p)) (ls : l ≤ s)
    (mn : 0 ≤ M) (kn : 0 ≤ H) (lb : 1 ≤ L) (un : 0 ≤ U)
    (rs : logSize n p^3/(n:ℝ) ≤ 1)
include law fac kp ep eu cn lo hi short ls mn kn lb un rs

theorem joint_tilt [NeZero m] (size : m ≤ n) (gm : Measurable g) (cap : ∀ x, |g x| ≤ A) :
    let D := logSize n p
    let ω := jointWeights F l L U w
    let cost := bill (m:=m) (D^3/n) H (D^3/(n:ℝ)^2) ω
    let law' := sample (rowTilt Q g gm cap) m
    Integrable cost law' ∧
    (∫ x,cost x ∂law') ≤ (1+(paddedCost K η c L U+6)*colConst H A M)*(D^3/n) := by
  intro D ω cost law'
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have a : (m:ℝ)*(D^3/(n:ℝ)^2) ≤ D^3/n := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
      (show 0 ≤ D^3/(n:ℝ)^2 by unfold D;positivity)).trans_eq ?_
    field_simp;ring
  have mom : Moments (Q:Measure (Fin p → ℝ)) M :=
    ⟨fun j => (law.1 j).1,fun j => (law.1 j).2.2.1,fun j => (law.1 j).2.2.2⟩
  obtain ⟨ow,_,_,ws⟩ := joint_weights w law fac kp ep eu cn lo hi short ls
    (zero_le_one.trans lb) un
  exact price kn (by unfold D;positivity) mn a rs mom gm cap
    (fun j => le_trans (by positivity) (ow j)) ws

theorem over_budget (vp : 0 < V) :
    let D := logSize n p
    let ω := jointWeights F l L U w
    let cost := bill (m:=n) (D^3/n) H (D^3/(n:ℝ)^2) ω
    (sample Q n).real {x | V ≤ cost x} ≤
      ((1+(paddedCost K η c L U+6)*colConst H 0 M)/V)*(D^3/n) := by
  intro D ω cost
  let g := fun _ : Fin p → ℝ => (0:ℝ)
  have gm : Measurable g := measurable_const
  have cap : ∀ x, |g x| ≤ 0 := by simp [g]
  have t := joint_tilt w law fac kp ep eu cn lo hi short ls mn kn lb un rs
    (le_refl n) gm cap
  have eq : rowTilt Q g gm cap = Q := ProbabilityMeasure.toMeasure_injective
    (tilted_const (Q:Measure (Fin p → ℝ)) 0)
  rw [eq] at t
  have dp : 0 < D := zero_lt_one.trans_le (logSize_ge_one n p)
  have ow := (joint_weights w law fac kp ep eu cn lo hi short ls (zero_le_one.trans lb) un).1
  have nn (x : Rows n p) : 0 ≤ cost x := add_nonneg
    (by positivity : (0:ℝ) ≤ D^3/n)
    (sum_nonneg fun j _ => mul_nonneg (le_trans (by positivity) (ow j))
      (col_nn kn (by positivity) _ _))
  have q := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall nn) t.1 V).trans t.2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' vp).mpr q
#print axioms joint_tilt
#print axioms over_budget
end OrdinaryWildThreeHalves.Calibration.Endpoints
