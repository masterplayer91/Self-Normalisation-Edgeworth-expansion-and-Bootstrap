import HD44.WDecayMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore sign_norm sign_on)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {M L K H B A κ y R W g c₀ δ : ℝ}
variable {I : Finset (Fin p)} {s θ d : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {q : ι → ℕ}

theorem decay_quad (reg : Correction.Regular P M Y) (law : spectralBounds P κ K)
    (kn : 0 ≤ K) (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (kd : (I.card:ℝ) ≤ Dsize n p) :
    MarkLF.quadratic Y θ ≤ (K+1)*L*((I.card:ℝ)*Dsize n p) := by
  rw [←MarkLF.freq_quad,mul_assoc]
  exact (Uniform.Cubic.freq_energy reg law ht kd).trans
    (mul_le_mul_of_nonneg_left tp (by positivity))

def decayBill (M K L W δ R : ℝ) := (K+1)*L/2 + |MarkLF.kPrice M L| + W*δ + R+1

theorem decay_threshold (gp : 0 < g) (M K L W δ R : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ decayBill M K L W δ R ≤ g*H^2 := by
  let b := decayBill M K L W δ R
  refine ⟨max 1 (√(b/g)),le_max_left ..,?_⟩
  rw [mul_comm g,←div_le_iff₀ gp]
  exact (Real.sqrt_le_iff.mp (le_max_right 1 (√(b/g)))).2

theorem decay_exponent (wn : 0 ≤ W) (gp : 0 < g)
    (hp : 1 ≤ H) (bill : decayBill M K L W δ R ≤ g*H^2)
    (lo : H*√(I.card:ℝ)*√(Dsize n p) ≤ y)
    (qa : MarkLF.quadratic Y θ ≤ (K+1)*L*((I.card:ℝ)*Dsize n p))
    (mass : A ≤ δ*((I.card:ℝ)*Dsize n p)) :
    MarkLF.quadratic Y θ/2 - g*y^2 + MarkLF.kPrice M L*I.card + W*A ≤
      -(R+1)*((I.card:ℝ)*Dsize n p) := by
  have hn := zero_le_one.trans hp
  have dn := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have large := pow_le_pow_left₀ (by positivity) lo 2
  rw [mul_pow,mul_pow,Real.sq_sqrt dn,Real.sq_sqrt (Nat.cast_nonneg _)] at large
  have c : MarkLF.kPrice M L*I.card ≤ |MarkLF.kPrice M L| *((I.card:ℝ)*Dsize n p) :=
    mul_le_mul (le_abs_self _) (le_mul_of_one_le_right (Nat.cast_nonneg _) size_lb)
      (Nat.cast_nonneg _) (abs_nonneg _)
  have w := mul_le_mul_of_nonneg_right bill (show 0 ≤ (I.card:ℝ)*Dsize n p by positivity)
  unfold decayBill at w
  linarith only [qa,c,w,mul_le_mul_of_nonneg_left large gp.le,mul_le_mul_of_nonneg_left mass wn]

theorem decay_both {X Z : ℂ} {D : ℝ} (dp : 1 ≤ D)
    (e : ‖X-Z‖ ≤ exp (-(R+1)*D)) (z : ‖Z‖ ≤ exp (-(R+1)*D)) :
    ‖X‖ ≤ exp (-R*D) := by
  have te : (2:ℝ) ≤ exp D := by linarith only [dp,add_one_le_exp D]
  rw [← sub_add_cancel X Z]
  refine (norm_add_le _ _).trans ((add_le_add e z).trans ?_)
  rw [←two_mul]
  exact (mul_le_mul_of_nonneg_right te (exp_nonneg _)).trans_eq
    (by rw [←exp_add];congr 1;ring)

end HD44.Six.Counts.SparseRank.TrialPoly
