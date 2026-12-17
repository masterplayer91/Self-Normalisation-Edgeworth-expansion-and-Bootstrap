import HD44.XGFormula
import HD44.XGExpect
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open TrialPoly (innerBall)
open Tiles (jointScale jointScale_pos jointScale_one jointScale_mem)
theorem formulaAll (n : ℕ) [NeZero n] (P : RowLaw p) (F : Mat p) (q t : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    RadialSix (probeScalar n P F q t I κ u) := by
  intro x v
  let μ := (P:Measure (Vec p))
  have h4 := Poly.Formula.integral μ (fun w => formula4 n P F q t I κ (popDirection n w) u x v)
    (fun d => param_int μ (popDirection_meas n p) (Tilt.clip_norm n)
      (scalar4_cont n P F q t I κ u) (d • x,d • v))
  have h33 := Poly.Formula.integral (μ.prod μ) (fun w => formula33 n P F q t I κ
      (popDirection n w.1) (popDirection n w.2) u x v)
    (fun d => param_int (μ.prod μ) (clipPair_meas n p) (clipPair_bound n)
      (scalar33_cont n P F q t I κ u) (d • x,d • v))
  exact ((h4.scale n).add (h33.scale ((n:ℂ)^2/2))).sub
    ((formula22 n P F q t I κ u x v).scale (1/n))

theorem node_mem (i : Fin 6) (hx : x ∈ innerBall n I 1) : Poly.node i • x ∈ innerBall n I 1 := by
  refine le_trans (b:=len I x) ?_ hx
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  change _ ≤ len I x ^ 2
  rw [Uniform.Cubic.len_sq,Uniform.Cubic.len_sq]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum]
  have ni := Poly.node_bound i
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ni.1 ni.2)

theorem RadialSix.bound {f : (I → ℝ) × (I → ℝ) → ℂ} (hf : RadialSix f)
    {C : ℝ} (_cn : 0 ≤ C) (ne : I.Nonempty)
    (bd : ∀ x v, x ∈ innerBall n I 1 → v ∈ innerBall n I 1 → ‖f (x,v)‖ ≤ C)
    (x v : I → ℝ) : ‖f (x,v)‖ ≤ 6^7*C*jointScale I x v^6 := by
  let d := jointScale I x v
  have dp : 0 < d := jointScale_pos I x v
  have hm := jointScale_mem n ne x v
  have a := hf (d⁻¹ • x) (d⁻¹ • v) d
  simp only [smul_inv_smul₀ dp.ne'] at a
  rw [a]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 6, (6*d)^6*C := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (Poly.weight_bound (jointScale_one I x v) i)
        (bd _ _ (node_mem i hm.1) (node_mem i hm.2)) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];push_cast;unfold d;ring

theorem polynomial_bound {f : (I → ℝ) × (I → ℝ) → ℂ} (hf : RadialSix f)
    {G : ℝ} (ne : I.Nonempty)
    (bd : ∀ x v, x ∈ innerBall n I 1 → v ∈ innerBall n I 1 → ‖f (x,v)‖ ≤ exp (G*I.card))
    (x v : I → ℝ) : ‖f (x,v)‖ ≤ (6^7*exp |G|)^I.card*jointScale I x v^9 := by
  refine (hf.bound (exp_pos _).le ne bd x v).trans ?_
  rw [mul_pow,←exp_nat_mul]
  have d := jointScale_one I x v
  exact mul_le_mul (mul_le_mul (le_self_pow₀ (by norm_num) ne.card_pos.ne')
    (exp_le_exp.mpr (by rw [mul_comm];gcongr;exact le_abs_self _)) (exp_pos _).le (by positivity))
    (pow_le_pow_right₀ d (by decide)) (pow_nonneg (zero_le_one.trans d) _) (by positivity)

end HD44.Six.Counts.SparseRank.Pop
