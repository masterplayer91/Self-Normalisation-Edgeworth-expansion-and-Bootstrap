import SelfNormalized.Section838StripWidth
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
set_option maxHeartbeats 3000000
variable (w : Weights ι p)

theorem half_split [NeZero (k+m)] [NeZero p] (hn : 0 ≤ H) (cn : 0 ≤ c)
    (nn : ∀ j,0 ≤ ω j) (x : Rows (k+m) p) :
    let n := k+m
    let r := logSize n p ^3/(n:ℝ)^2
    let W := w.radius n D M τ B L d Y (halves k m x).1 +
             w.radius n D M τ B L d Y (halves k m x).2
    W + c*bill (logSize n p ^3/n) H r ω x ≤
       half w n D M τ B L d Y H c ω (halves k m x).1 +
       half w n D M τ B L d Y H c ω (halves k m x).2 := by
  intro n r W
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have h := Endpoints.split (halves k m x).1 (halves k m x).2 hn
     (show 0 ≤ r by unfold r; positivity) (show 0 ≤ logSize n p ^3 / n by positivity) nn
  rw [recover_halves] at h
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h cn)).trans_eq
    (by unfold W half r; ring)

def budget (n p : ℕ) (M τ A B K L D C H c : ℝ) :=
  padCost M τ A B K L * (D^3/n)/√D +
    c*((1+C*colConst (2*H) A M)*(logSize n p^3/n))

theorem tilted_budget [NeZero m] [NeZero n] [NeZero p]
    (law : dataClass P M κ U) (mn : 0 ≤ M) (kn : 0 ≤ K) (bn : 0 ≤ B) (ln : 0 ≤ L)
    {v : Vec p → ℝ} (vm : Measurable v)
    (v₂ : Integrable (fun x => v x^2) (P : Measure (Vec p)))
    (vb : (∫ x, v x^2 ∂(P : Measure (Vec p))) ≤ 1)
    (cap : ∀ x, |a*v x| ≤ A)
    (size : m ≤ n) (bal : n ≤ 3*m) (dn : 1 ≤ D) (atilt : a^2 ≤ K*(D/n)) (dsmall : d^2 ≤ D/n)
    (rs : logSize n p^3/n ≤ 1) (hn : 0 ≤ H) (cn : 0 ≤ c)
    (nn : ∀ j,0 ≤ ω j) (ws : ∑ j, ω j ≤ C) :
    let T := (Base.sample P m).tilted (fun x=>∑ i,a*v (x i))
    let W := half (m:=m) w n D M τ B L d (rowScore P w τ d) H c ω
    Integrable W T ∧ (∫ x,W x ∂T) ≤ budget n p M τ A B K L D C H c := by
  dsimp only
  rw [Base.sample_tilt_eq P (fun x => a*v x) (measurable_const.mul vm) cap]
  have mom : Moments (P : Measure (Fin p → ℝ)) M :=
     ⟨fun j => (law.1 j).1,fun j => (law.1 j).2.2.1,fun j => (law.1 j).2.2.2⟩
  obtain ⟨padI,padE⟩ := w.cubic_budget (τ:=τ) mom mn kn bn ln vm v₂ vb cap bal dn atilt dsmall
  obtain ⟨billI,billE⟩ := cubic (D:=logSize n p) size hn (zero_le_one.trans (logSize_ge_one n p)) mn rs mom (measurable_const.mul vm) cap nn ws
  have ai := padI.div_const (√D)
  have bi := billI.const_mul c
  refine ⟨ai.add bi,?_⟩
  unfold half Weights.radius rowScore
  rw [integral_add ai bi,integral_div,integral_const_mul]
  exact add_le_add (div_le_div_of_nonneg_right padE (sqrt_nonneg _)) (mul_le_mul_of_nonneg_left billE cn)

#print axioms half_split
#print axioms tilted_budget
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
