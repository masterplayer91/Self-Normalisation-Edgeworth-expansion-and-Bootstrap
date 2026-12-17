import EndpointDamping
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 900000

open ProbabilityTheory

theorem freq_power (k j : ℕ) : Integrable (fun z : V k => ‖z‖^j) (freq k) := by
  have e (t : ℝ) : Integrable (fun x : ℝ => exp (t*x)) (gaussianReal 0 1) := by
    have mg : (∫ x : ℝ, exp (t*x) ∂gaussianReal 0 1) = exp (t^2/2) := by
      simpa [mgf] using (mgf_gaussianReal (X:=id) (p:=gaussianReal 0 1) (μ:=0) (v:=1) Measure.map_id t)
    by_contra h;rw [integral_undef h] at mg;exact (Real.exp_ne_zero _ mg.symm)
  have h := integrable_pow_abs_of_integrable_exp_mul (X:=id) (t:=(1:ℝ)) one_ne_zero (e 1) (e (-1)) j
  have ci (i : Fin k) (_ : i ∈ univ) : Integrable (fun z : V k => |z i|^j) (freq k) :=
    ((PositiveScalar.eval_preserve (gaussianReal 0 1) i).integrable_comp h.aestronglyMeasurable).2 h
  apply ((integrable_const (1:ℝ)).add (integrable_finset_sum univ ci)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^j)]
  by_cases h1 : ‖z‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg _) h1).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => by positivity))
  have np : 0 < ‖z‖ := by linarith
  obtain ⟨i,eq⟩ : ∃ i, ‖z i‖ = ‖z‖ := by
    by_contra! bad
    exact (lt_irrefl _) ((pi_norm_lt_iff np).mpr fun l =>
      lt_of_le_of_ne (norm_le_pi_norm z l) (bad l))
  rw [←eq,Real.norm_eq_abs]
  exact (single_le_sum (f:=fun l => |z l|^j) (fun _ _ => by positivity)
    (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem sup_to_energy (z : V k) (sp : 0 < σ) : σ⁻¹ * ‖z‖ ≤ 2+energy σ z := by
  have en : 0 ≤ energy σ z := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← abs_of_pos (inv_pos.mpr sp),← Real.norm_eq_abs,← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2+energy σ z)).mpr
  intro i
  have si : (z i/σ)^2 ≤ energy σ z :=
    single_le_sum (f:=fun j => (z j/σ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,←div_eq_inv_mul]
  nlinarith [sq_abs (z i/σ),sq_nonneg (|z i/σ|-1)]

def massCoef (k : ℕ) (σ : ℝ) := (√(2*π)*σ)⁻¹^k

theorem tilted_volume (k j : ℕ) {c U A : ℝ} (cp : 0 < c) (up : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let σ := (n:ℝ)^(-A)
    ∀ d : V k → ℂ, Measurable d →
      (∀ z, ‖d z‖ ≤ U * exp (-c * min (energy σ z) n)) →
      Integrable (fun z => ‖z‖^j * ‖d z‖) (freq k) ∧
      massCoef k σ * σ⁻¹^j * (∫ z, ‖z‖^j * ‖d z‖ ∂freq k) ≤ C := by
  let X := (√(2*π))⁻¹^k
  let B := polyCost j c
  let M := ∫ z, ‖z‖^j ∂freq k
  have Bp : 0 < B := by dsimp [B,polyCost];positivity
  have Mn : 0 ≤ M := integral_nonneg (fun z => by positivity)
  let Vc := (√(2*π))⁻¹^2 * √(π/(c/2))
  refine ⟨U*B*Vc^k+X*U*M,by unfold Vc X; positivity,?_⟩
  have decay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A*k+A*j) c cp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [decay.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with n hn hn0
  intro σ d md hd
  have np : 0 < (n:ℝ) := by exact_mod_cast hn0
  have sp : 0 < σ := by unfold σ; positivity
  let P := massCoef k σ
  have pp : 0 < P := by unfold P massCoef; positivity
  have bp : 0 ≤ c/2 := by positivity
  let G := fun z : V k => exp (-(c/2)*energy σ z)
  have en (z : V k) : 0 ≤ energy σ z := sum_nonneg fun _ _ => sq_nonneg _
  have gi : Integrable G (freq k) := by
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold G energy; fun_prop)
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ G z from (exp_pos _).le)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp) (en z))
  have fi : Integrable (fun z => ‖z‖^j*‖d z‖) (freq k) := by
    apply ((freq_power k j).mul_const U).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^j * ‖d z‖)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (hd z).trans (mul_le_of_le_one_right up.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (le_min (en z) np.le))))
  refine ⟨fi,?_⟩
  let Y := P*σ⁻¹^j*U*exp (-c*n)
  have yp : 0 < Y := by dsimp [Y];positivity
  let T := P*(U*B)
  have tp : 0 < T := by unfold T;positivity
  have pt (z : V k) :
      P*σ⁻¹^j * (‖z‖^j * ‖d z‖) ≤ T * G z + Y * ‖z‖^j := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd z) (by positivity : 0 ≤ ‖z‖^j))
      (by positivity : 0 ≤ P*σ⁻¹^j)).trans
    rcases le_total (energy σ z) (n:ℝ) with l|l
    · rw [min_eq_left l]
      apply le_add_of_le_of_nonneg _ (by positivity)
      have q := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (sup_to_energy z sp) j) (exp_pos (-c*energy σ z)).le).trans (poly_gaussian cp (en z) j)
      rw [mul_pow] at q
      dsimp [T,G,B]
      nlinarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ P*U by positivity)]
    · rw [min_eq_right l]
      exact le_add_of_nonneg_of_le (mul_nonneg tp.le (exp_pos _).le) (by unfold Y;apply le_of_eq;ring)
  have cmp := integral_mono ((fi.const_mul (P*σ⁻¹^j))) ((gi.const_mul T).add ((freq_power k j).const_mul Y)) pt
  simp only [Pi.add_apply] at cmp
  rw [integral_const_mul,integral_add (gi.const_mul T) ((freq_power k j).const_mul Y),
    integral_const_mul,integral_const_mul] at cmp
  apply cmp.trans
  apply add_le_add
  · have gv := gaussian_frequency_volume (by positivity : 0 < c/2) sp k
    apply (mul_le_mul_of_nonneg_left gv tp.le).trans_eq
    have eq : P*((√(2*π))⁻¹*(σ*√(π/(c/2))))^k = Vc^k := by
      dsimp [P,massCoef,Vc];rw [←mul_pow];congr 1;field_simp;ring
    rw [←eq]; unfold T;ring
  · apply mul_le_mul_of_nonneg_right _ Mn
    have e : P*σ⁻¹^j=X*(n:ℝ)^(A*k+A*j) := by
      dsimp [P,σ,X,massCoef]
      rw [mul_inv,mul_pow,←rpow_neg np.le,neg_neg,←rpow_mul_natCast np.le,
        ←rpow_mul_natCast np.le,rpow_add np];ring
    unfold Y;rw [e]
    change (n:ℝ)^(A*k+A*j)*exp (-c*n) ≤ 1 at hn
    nlinarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ X*U by unfold X;positivity)]

end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.tilted_volume
