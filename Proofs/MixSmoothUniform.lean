import MixSmoothDecay
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 900000

def Volume (k j n : ℕ) (C c U A : ℝ) : Prop :=
  let σ := (n:ℝ)^(-A)
  ∀ d : V k → ℂ, Measurable d →
    (∀ z, ‖d z‖ ≤ U * exp (-c * min (energy σ z) n)) →
    Integrable (fun z => ‖z‖^j * ‖d z‖) (freq k) ∧
    massCoef k σ * σ⁻¹^j * (∫ z, ‖z‖^j * ‖d z‖ ∂freq k) ≤ C

theorem smooth_transform (k D : ℕ) {c U A : ℝ} (cp : 0 < c) (up : 0 < U) (ap : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let σ := (n:ℝ)^(-A)
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V k),
    Measurable X →
    (∀ a : V k, (∀ i, |a i| ≤ 1) →
      Integrable (fun x => 1*exp (dot a (X x))) μ ∧
      ∀ z, ‖transform μ (fun _ => 1) X a z‖ ≤ U * exp (-c * min (∑ i,z i^2) n)) →
    Strong D C (density σ μ (fun _ => 1) X) := by
  have h (j : ℕ) : ∃ T : ℝ, 0 < T ∧ ∀ᶠ n : ℕ in atTop, Volume k j n T c U A :=
    tilted_volume k j cp up
  choose T tp ht using h
  let B := fun i => (2*π*‖pair k‖)^i * T i
  obtain ⟨C,cp',cc⟩ := globalize k D B (fun j => by have := tp j; unfold B; positivity)
  have vol : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range (D+1), Volume k i n (T i) c U A :=
    (eventually_all_finset _).mpr (fun i _ => ht i)
  refine ⟨C,cp',?_⟩
  filter_upwards [vol,eventually_ge_atTop 1] with n hv hn
  intro σ Ω _ μ _ X hX hF
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le n1
  have sp : 0 < σ := rpow_pos_of_pos np _
  have s1 : σ ≤ 1 := rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  have uk : σ^2*(k:ℝ)/2 ≤ k := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ sp.le s1 : σ^2 ≤ 1) (Nat.cast_nonneg (α:=ℝ) k)]
  apply cc _ uk
  intro s
  let a := signVec s
  obtain ⟨hi,hz⟩ := hF a (fun i => (signVec_abs s i).le)
  let d := band μ X σ a
  have md : Measurable d := band_meas μ X hX σ a
  have db (z : V k) : ‖d z‖ ≤ U * exp (-c * min (energy σ z) n) := by
    have e : (∑ i, ((σ⁻¹ • z) i)^2) = energy σ z := by
      simp [energy, Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    unfold d band
    rw [norm_mul,wave_norm,one_mul,←e]
    exact hz _
  have bound (j : ℕ) (hj : j ≤ D) := hv j (mem_range.mpr (by omega)) d md db
  obtain ⟨sf,sb⟩ := synth_deriv sp d md (fun j hj => (bound j hj).1)
  refine ⟨synth σ d,sf,?_,?_⟩
  · intro i hi' y
    exact (sb i hi' y).trans (mul_le_mul_of_nonneg_left (bound i hi').2 (by positivity))
  · intro y
    have h' := band_eq μ X hX sp (signVec s) hi y
    rw [signVec_dot] at h'
    exact h'

def smoothLaw (P : RowLaw p) (L : ℝ) (m n : ℕ) (σ : ℝ) :=
  density σ (Measure.pi (fun _ : Fin m => boundedLaw P L))
    (fun _ => 1) (block (boundedLaw P L) n)

/-- For an arbitrary smoothing power A and each fixed finite differentiation order,
the centered bounded component has a smooth density with an exponential
envelope uniform in n, m, P and the ratio of m to n on [1/8,1]. -/
theorem bounded_smoothing (p D : ℕ) (hp : 0 < p) (qp : 0 < q)
    (M : ℝ) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) {A : ℝ} (ap : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, m ≤ n → n ≤ 8*m → ∀ P : RowLaw p,
      momentBound P q M → projectedGap P p b ρ →
      IsProbabilityMeasure (boundedLaw P L) ∧
      Strong D C (smoothLaw P L m n ((n:ℝ)^(-A))) := by
  filter_upwards [bounded_component p (M:=M) qp bp r0 r1] with L hL
  obtain ⟨C,cp,t⟩ := smooth_transform (p+p) D (shape_pos bp r0 r1)
    (exp_pos ((radius p L)^2)) ap
  have lim : Tendsto (fun n : ℕ => stepSize n * radius p L) atTop (𝓝 0) := by
    have g := (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop).mul_const (radius p L)
    simpa [stepSize,Function.comp_def,sqrt_eq_rpow] using g
  refine ⟨C,cp,?_⟩
  filter_upwards [t,lim.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with n hn sm np
  intro m mn nm P mom gap
  obtain ⟨mass,hprob,damp⟩ := hL.2 P mom gap
  have hh : Component (boundedLaw P L) b ρ := by
    simpa only [Component,Nat.cast_one] using damp 1 univ
      (show (univ:Finset (Fin p)).Nonempty from ⟨⟨0,hp⟩,mem_univ _⟩)
  have bd := lift_ae P hL.1 (by linarith)
  letI : IsProbabilityMeasure (boundedLaw P L) := hprob
  letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin m => boundedLaw P L)) :=
    Measure.pi.instIsProbabilityMeasure _
  refine ⟨hprob,hn _ _ (block_m _ _ _) ?_⟩
  intro a ha
  exact ⟨block_int _ bd _ _ a ha, fun z => transform_bound _ bd hh bp r0 r1 mn nm np sm a z ha⟩

end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.bounded_smoothing
