import SelfNormalized.Section835Shield
import SelfNormalized.Section835Prefactor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {L : ℝ} {μ : Measure (Fin n → ℝ)} {I : Finset (Fin n)}
variable {x y : Fin n → ℝ}

/-- This is the fixed-n consequence of bounded_design_mills_ordinary.
It is instantiated from the proof of Theorem 4.1. -/
def ScalarMills (μ : Measure (Fin n → ℝ)) (δ C : ℝ) : Prop :=
  ∀ (d : Fin n → ℝ) (s : ℝ), 0 < s → ∑ i, d i^2 = 1 → (∀ i, (1+s)*|d i| ≤ δ) →
  μ.real {w : Fin n → ℝ | s^2 ≤ (ratioI univ (fun i => w i*d i))^2} ≤
    C*exp (-(s^2)/2)/(1+s)*exp (C*(1+s)^3*(∑ i, |d i|^3))

theorem mills_short [NeZero p] [IsProbabilityMeasure μ] (m : ScalarMills μ δ C) (dp : 0 < δ) (cn : 0 ≤ C)
    (cb : CentralBound p t D L A) (tn : 0 ≤ t) (hn : 0 ≤ H)
    (rn : 0 ≤ r) (rs : r ≤ 1) (sz : n*r ≤ 1)
    (large : A^2*(2*H) ≤ δ^4*D)
    (g : goodFourth x y I D r H)
    (ct : (Iᶜ.card:ℝ) ≤ ∑ i,min 1 (r*(x i)^4))
    (sm : (∑ i,min 1 (r*(x i)^4)) < t^2/2) :
    let q := √(t^2-(Iᶜ.card:ℝ))
    let E := skewCost C A H
    μ.real {w : Fin n → ℝ | q < ratioI I (fun i => w i*y i)} ≤
      tailConst C L E*((1:ℝ)/p)*exp ((t^2-q^2)/2+(E+1-1/2)*(∑ i,min 1 (r*(x i)^4))) := by
  intro q E
  let U := ∑ i,min 1 (r*(x i)^4)
  have un : 0 ≤ U := sum_nonneg (fun _ _ => le_min zero_le_one (by positivity))
  have q0 : 0 < t^2-(Iᶜ.card:ℝ) := by linarith only [ct,sm,un]
  have qp : 0 < q := sqrt_pos.mpr q0
  have qq : q^2 = t^2-(Iᶜ.card:ℝ) := sq_sqrt q0.le
  have qt : q ≤ t := le_of_sq_le_sq (by linarith only [qq, Nat.cast_nonneg (α:=ℝ) Iᶜ.card]) tn
  have tq : t ≤ 2*q := le_of_sq_le_sq (by linarith only [qq,ct,sm,un]) (by positivity)
  have sq : (1+q)^2 ≤ A*D := by
    apply le_trans _ cb.height
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (qt.trans (le_max_left ..))) 2
  have j := g.apply (C:=C) hn rn rs sz cb.dim cb.scale dp sq large
  have d := m _ q qp (axis_unit g.1) j.1
  have inc : {w : Fin n → ℝ | q < ratioI I (fun i => w i*y i)} ⊆
      {w : Fin n → ℝ | q^2 ≤ (ratioI univ (fun i => w i*axis I y i))^2} := by
    intro w hw
    change q^2 ≤ (ratioI univ (fun i => w i * axis I y i))^2
    rw [axis_ratio g.1 w]
    exact pow_le_pow_left₀ qp.le (le_of_lt hw) 2
  have en : 0 ≤ E := by unfold E skewCost; have := cb.scale;positivity
  exact ((measureReal_mono inc).trans d).trans
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr j.2) (by positivity)).trans
      (prefactor cb un tn qp.le tq cn en))

#print axioms mills_short
end OrdinaryWildThreeHalves.Calibration.Endpoints
