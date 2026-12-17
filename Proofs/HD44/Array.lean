import HD44.TailMGF
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
open Wild45 (setAt)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {f : E → ℝ} {Q : Fin n → ProbabilityMeasure E} {Y : Fin n → E → ℝ}
  {g : (Fin n → E) → ℝ} {i : Fin n}

variable {D σ : ℝ} {X U : Fin n → E → ℝ}
def Erow (Q : Fin n → ProbabilityMeasure E) (X : Fin n → E → ℝ) (i : Fin n) :=
  ∫ z,X i z ∂(Q i:Measure E)

def power (X : Fin n → E → ℝ) (k : ℕ) (i : Fin n) (z : E) := X i z ^ k
def moment (Q : Fin n → ProbabilityMeasure E) (X : Fin n → E → ℝ) (k : ℕ) :=
  ∑ i,Erow Q (power X k) i
def linear (σ : ℝ) (X U : Fin n → E → ℝ) (i : Fin n) (z : E) :=
  σ * X i z + U i z

/-- U may record deletions. It is zero wherever the kept variable is nonzero. -/
structure ArrayBound (Q : Fin n → ProbabilityMeasure E) (X U : Fin n → E → ℝ)
    (D s C : ℝ) : Prop where
  big : 1 ≤ C
  Dp : 1 ≤ D
  loc : s^2 ≤ C*D
  bx : ∀ i, BD (X i)
  bu : ∀ i, BD (U i)
  max : ∀ i z, |X i z| ≤ C
  bit : ∀ i z, U i z = 0 ∨ (U i z = 1 ∧ X i z = 0)
  drift : (∑ i, (|Erow Q X i| + Erow Q U i)) ≤ C
  second : |moment Q X 2 - s^2| ≤ C
  fourth : D*moment Q X 4 ≤ C

variable (h : ArrayBound Q X U D s C)
include h
theorem unbiased_mark (i : Fin n) : 0 ≤ Erow Q U i := by
  apply integral_nonneg;intro z;rcases h.bit i z with e|⟨e,_⟩ <;> simp [e]

theorem bd_linear (σ : ℝ) (i) : BD (linear σ X U i) :=
  ((BD.const σ).mul (h.bx i)).add (h.bu i)
theorem cap_linear (sig : |σ|=1) (i) (x) : |linear σ X U i x| ≤ C := by
  unfold linear
  rcases h.bit i x with e|⟨e,t⟩
  · rw [e,add_zero,abs_mul,sig,one_mul];exact h.max _ _
  rw [e,t,mul_zero,zero_add,abs_one]; exact h.big

theorem mean_linear (sig : |σ|=1) :
    (∑ i,|Erow Q (linear σ X U) i|) ≤ C := by
  apply le_trans _ h.drift
  apply sum_le_sum;intro i _
  have up := unbiased_mark h i
  unfold Erow linear at *
  rw [integral_add (((h.bx i).int _).const_mul _) ((h.bu i).int _),integral_const_mul]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,sig,one_mul,abs_of_nonneg up])

theorem linear_second (sig : |σ|=1) :
    moment Q (linear σ X U) 2 = moment Q X 2 + ∑ i,Erow Q U i := by
  unfold moment;rw [←sum_add_distrib];apply sum_congr rfl;intro i _
  have eq (z) : (linear σ X U i z)^2 = X i z ^2 + U i z := by
    unfold linear;rcases h.bit i z with e|⟨e,t⟩
    · rw [e,add_zero,mul_pow,←sq_abs σ,sig,one_pow,one_mul,add_zero]
    simp [e,t]
  unfold Erow power
  simp_rw [eq]
  exact integral_add ((h.bx i).sq.int _) ((h.bu i).int _)

theorem small_mean : (∑ i,Erow Q U i) ≤ C :=
  le_trans (sum_le_sum fun _ _ => le_add_of_nonneg_left (abs_nonneg _)) h.drift

theorem var_shift (sig : |σ|=1) (d : Fin n → ℝ) :
    s^2-C-C^2 ≤ ∑ i,∫ z,(linear σ X U i z-d i)^2 ∂(Q i:Measure E) := by
  let Y := linear σ X U
  have iy := bd_linear h σ
  have vr (i) : Erow Q (power Y 2) i - (Erow Q Y i)^2 ≤
      ∫ z,(Y i z-d i)^2 ∂(Q i:Measure E) := by
    have e (z) : (Y i z-d i)^2 = Y i z ^2-2*d i*Y i z + d i^2 := by ring
    simp_rw [e]
    have ii : Integrable (fun z => Y i z ^2-2*d i*Y i z) (Q i:Measure E) :=
      ((iy i).sq.int _).sub (((iy i).int _).const_mul _)
    rw [integral_add ii (integrable_const _),integral_sub ((iy i).sq.int _)
      (((iy i).int _).const_mul _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    unfold Erow power Y; nlinarith only [sq_nonneg ((∫ z,linear σ X U i z ∂(Q i:Measure E))-d i)]
  have sm := mean_linear h sig
  have z (i) : (Erow Q Y i)^2 ≤ C* |Erow Q Y i| := by
    have v := (single_le_sum (f:=fun i => |Erow Q Y i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans sm
    rw [←sq_abs, sq]; exact mul_le_mul_of_nonneg_right v (abs_nonneg _)
  have l := sum_le_sum (s:=univ) (fun i _ => z i)
  rw [←mul_sum] at l
  have m : (∑ i,Erow Q Y i ^2) ≤ C^2 :=
    l.trans ((mul_le_mul_of_nonneg_left sm (zero_le_one.trans h.big)).trans_eq (sq _).symm)
  apply le_trans _ (sum_le_sum (s:=univ) fun i _ => vr i)
  rw [sum_sub_distrib]
  change s^2-C-C^2 ≤ moment Q (linear σ X U) 2 - _
  rw [linear_second h sig]
  linarith only [m,(abs_le.mp h.second).1, sum_nonneg (s:=univ) (fun i _ => unbiased_mark h i)]
end Mill

end HD44.Six
