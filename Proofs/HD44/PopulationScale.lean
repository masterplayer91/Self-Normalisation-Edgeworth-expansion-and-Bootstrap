import HD44.ScaledStencils
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
variable {n p : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {l l₀ a b c x y : Vec p}

variable [NeZero p] [NeZero n] {q η T α : ℝ} {F : Mat p}

def rawCorrection (P : RowLaw p) (n : ℕ) (F : Mat p) (q α : ℝ) (I : Finset (Fin p)) :=
  (∫ x, d4 n q α (rowsOf F) (Osc.clip n x) I ∂(P : Measure (Vec p))) +
    (1/2:ℝ) * (∫ z, d33 n q α (rowsOf F) (Osc.clip n z.1)
       (Osc.clip n z.2) I ∂((P : Measure (Vec p)).prod (P : Measure (Vec p))))

lemma pop_scaled (x : Vec p) : popDirection n x = (√(n:ℝ))⁻¹ • Osc.clip n x := by
  funext j
  simp [popDirection,Osc.clip,div_eq_inv_mul]

theorem pop_scale (h : Central n (rowsOf F) q η T α) (P : RowLaw p)
    (hi : I.card ≤ order n p) :
    popJet P n F q α I = rawCorrection P n F q α I / n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have cp := inv_pos.mpr (sqrt_pos.mpr np)
  rw [pop_derivatives h P hi,rawCorrection]
  have e₄ : (√(n:ℝ))⁻¹ ^ 4 = ((n:ℝ)^2)⁻¹ := by
    rw [inv_pow,show 4=2*2 from rfl,pow_mul,sq_sqrt np.le]
  have e₆ : (√(n:ℝ))⁻¹ ^ 6 = ((n:ℝ)^3)⁻¹ := by
    rw [inv_pow,show 6=2*3 from rfl,pow_mul,sq_sqrt np.le]
  simp only [pop_scaled, h.scale_fourth _ hi cp,h.scale_paired _ _ hi cp,
    integral_const_mul,e₄,e₆]
  field_simp
  ring

theorem root_rate (n p : ℕ) [NeZero p] [NeZero n] :
    √(goalRate n p) = Dsize n p ^ 3 / (n:ℝ) := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [goalRate,show 6=3*2 from rfl,pow_mul,← div_pow,Real.sqrt_sq (by positivity)]

def RawBound (P : RowLaw p) (n : ℕ) (F : Mat p) (q α B : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    |rawCorrection P n F q α I| ≤ Dsize n p ^ 3 * cover (table F q) (B/2) I

theorem pop_size_iff (h : Central n (rowsOf F) q η T α) (P : RowLaw p)
    {B : ℝ} (rs : goalRate n p ≤ 1) :
    JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q α) ↔ RawBound P n F q α B := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have s : √(goalRate n p) ≤ 1 := by simpa using sqrt_le_sqrt rs
  rw [root_rate] at s
  unfold JetBound RawBound
  apply forall_congr'
  intro I
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hi
  simp only [pop_scale h P hi,Real.sqrt_zero,sum_const_zero,add_zero,min_eq_right s,root_rate,
    abs_div,abs_of_pos np]
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right np]

end Tilt

end HD44.Six.Counts.SparseRank
