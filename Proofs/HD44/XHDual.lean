import HD44.XHExtract
import HD44.XHPower
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

variable [NeZero n] {G : ι → Ω → ℂ}

def factor (μ : Measure Ω) (f : Ω → ℂ) (G : ι → Ω → ℂ) (z : ι → ℂ) :=
  ∫ x, f x * Complex.exp (mark G z x) ∂μ

def iid (μ : Measure Ω) (n : ℕ) : Measure (Fin n → Ω) :=
  Measure.pi (fun _ => μ)

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (iid μ n) :=
  by unfold iid; infer_instance

def numerator (n : ℕ) (f : Ω → ℂ) (X : Fin n → Ω) := ∏ i,f (X i)
def slot (n : ℕ) (G : ι → Ω → ℂ) (j : ι) (X : Fin n → Ω) := ∑ i,G j (X i)

theorem iid_factor (μ : Measure Ω) [IsFiniteMeasure μ] (n : ℕ)
    (f : Ω → ℂ) (G : ι → Ω → ℂ) (z : ι → ℂ) :
    (∫ X, numerator n f X * Complex.exp (∑ j,z j * slot n G j X) ∂iid μ n) =
      factor μ f G z ^ n := by
  let ms : ∀ _ : Fin n, MeasureSpace Ω := fun _ => ⟨μ⟩
  have hc := @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => Ω)
    (fun _ x => f x * Complex.exp (mark G z x)) ms (fun i => inferInstanceAs (SigmaFinite μ))
  change (∫ X,∏ i,f (X i) * Complex.exp (mark G z (X i)) ∂iid μ n) =
    ∏ _ : Fin n, factor μ f G z at hc
  have sw (X : Fin n → Ω) : (∑ j,z j*slot n G j X) = ∑ i,mark G z (X i) := by
    simp only [slot,mul_sum,mark]
    rw [sum_comm]
  simpa only [prod_mul_distrib,←Complex.exp_sum,prod_const,card_univ,Fintype.card_fin,
    numerator,sw] using hc

def Valid (μ : Measure Ω) (n : ℕ) (f : Ω → ℂ) (G : ι → Ω → ℂ) (R X L : ℝ) :=
  ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ R) →
    (n:ℝ)*‖first μ f G z‖ ≤ X ∧ (n:ℝ)*‖second μ f G z‖ ≤ X^2 ∧
    (n:ℝ)*‖factor μ f G z - quad μ f G z‖ ≤ X^4 ∧
    (n:ℝ)*(‖first μ f G z‖+‖second μ f G z‖+‖factor μ f G z - quad μ f G z‖) ≤ L

theorem quad_large (hf : Bdd f) (hg : ∀ i,Bdd (G i)) (ap : 1/2 ≤ A)
    (a : ‖∫ x,f x ∂μ‖ ≤ A) (xp : 0 < X) (h : Valid μ n f G R X L)
    (z : ι → ℂ) (hz : ∀ j, ‖z j‖ ≤ R / X) :
    ‖quad μ f G z ^ n‖ ≤ A^n * exp 4 := by
  let u := (X:ℂ) • z
  have hs (j : ι) : ‖u j‖ ≤ R := by
    rw [show u j = (X:ℂ)*z j from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,mul_comm]
    exact (le_div_iff₀ xp).mp (hz j)
  obtain ⟨p,q,_⟩ := h u hs
  have nz : (X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr xp.ne'
  rw [show z = (X:ℂ)⁻¹ • u by unfold u; rw [inv_smul_smul₀ nz],quad_smul μ hf hg]
  rw [show (4:ℝ) = 2*2 by norm_num]
  apply power ap (by norm_num)
  have d : (n:ℝ)*‖(X:ℂ)⁻¹ * first μ f G u‖ ≤ 1 := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,mul_left_comm]
    exact (inv_mul_le_iff₀ xp).mpr (by simpa using p)
  have e : (n:ℝ)*‖(X:ℂ)⁻¹ ^ 2 * second μ f G u‖ ≤ 1 := by
    rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,inv_pow,mul_left_comm]
    exact (inv_mul_le_iff₀ (by positivity : 0 < X^2)).mpr (by simpa using q)
  refine (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (show A ≥ ‖∫ x,f x ∂μ‖ from a) _)
    (Nat.cast_nonneg n)).trans ?_
  have p₁ := norm_add_le (∫ x,f x ∂μ) ((X:ℂ)⁻¹*first μ f G u)
  have p₂ := norm_add_le ((∫ x,f x ∂μ)+(X:ℂ)⁻¹*first μ f G u) ((X:ℂ)⁻¹^2*second μ f G u)
  linarith only [d,e,mul_le_mul_of_nonneg_left p₁ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left p₂ (Nat.cast_nonneg n)]

theorem both_small (a : ‖∫ x,f x ∂μ‖ ≤ A) (h : Valid μ n f G R X L)
    (z : ι → ℂ) (hz : ∀ j, ‖z j‖ ≤ R) :
    (n:ℝ)*(‖factor μ f G z‖-A) ≤ L ∧ (n:ℝ)*(‖quad μ f G z‖-A) ≤ L := by
  obtain ⟨_,_,_,sm⟩ := h z hz
  have n₁ := norm_add_le (∫ x,f x ∂μ) (first μ f G z)
  have n₂ := norm_add_le ((∫ x,f x ∂μ)+first μ f G z) (second μ f G z)
  have n₃ := norm_sub_norm_le (factor μ f G z) (quad μ f G z)
  have n₄ := norm_nonneg (factor μ f G z - quad μ f G z)
  constructor <;> refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) sm <;>
    unfold quad at * <;> linarith only [a,n₁,n₂,n₃,n₄]

end High
end HD44.Six.Counts.SparseRank.Pop
