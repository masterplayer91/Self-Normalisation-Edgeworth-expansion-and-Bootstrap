import SelfNormalized.Section838StripMGF
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 910000
open Set

def proj (n : ℕ) (r z : ℝ) (j : Fin p) (x : Rows n p) :=
  ∑ i,(z/√n)*cut (r*√n/√(logSize n p)) (x i j)

def discountCost (n p : ℕ) (M r z t : ℝ) :=
  let a := z/√n
  let h := r*√n/√(logSize n p)
  exp ((n:ℝ)*(a*(M/h^3)+a^2/2+(4+exp 1)*exp (a*h)*a^3*(1+M))-t)

theorem discount [NeZero n] [NeZero p] {z t : ℝ} (law : dataClass P M κ U)
    (rp : 0 < r) (zn : 0 ≤ z) (j : Fin p) (E : Set (Rows n p)) (em : MeasurableSet E) :
    (Base.sample P n).real (E ∩ {x | t ≤ proj n r z j x}) ≤
      discountCost n p M r z t * (tilt n n P z r j).real E := by
  let a := z/√n
  let h := r*√n/√(logSize n p)
  let μ := Base.sample P n
  let g := proj n r z j
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : 0 < h := by unfold h; positivity
  have an : 0 ≤ a := by unfold a; positivity
  have gm : Measurable g := by
    unfold g proj
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul
      ((cut_measurable _).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))))
  have gi : Integrable (fun x => exp (g x)) μ := by
    refine int_bdd _ gm.exp (V:=exp ((n:ℝ)*(a*h))) ?_
    intro x
    rw [abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    have e : g x ≤ ∑ _i : Fin n, a*h := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_cut_cap hp.le _)) an
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using e
  have low := tilted_event_pricing μ g t (E ∩ {x | t ≤ g x})
     (em.inter (measurableSet_le measurable_const gm)) gi (fun _ hx => hx.2)
  have mg := cut_linear_mgf_general (n:=n) P law j hp an (le_refl _)
  have fee : (∫x,exp (g x) ∂μ)*exp (-t) ≤ discountCost n p M r z t := by
    apply (mul_le_mul_of_nonneg_right mg (exp_nonneg (-t))).trans_eq
    rw [←exp_add,←sub_eq_add_neg] <;> rfl
  have down : (μ.tilted g).real (E ∩ {x | t ≤ g x}) ≤ (μ.tilted g).real E :=
    measureReal_mono fun _ hx => hx.1
  exact low.trans (mul_le_mul fee down measureReal_nonneg (exp_nonneg _))

#print axioms discount
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
