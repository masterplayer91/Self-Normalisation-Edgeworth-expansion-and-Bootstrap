import HD44.ScatterDesign
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {l : Labels ι p} {f c₀ H₁ G y₀ Z : ℝ} {hw : Weight ν}

def rows (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (α : Vec n) :=
  indRows (fun i => tiltedW ν hw (α i))

def Decay (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (α : Vec n)
    (Y : Rows n p) (l : Labels ι p) (r t : ι → ℝ) (u : Vec n) (B G : ℝ) :=
  ∃ S : Finset (Fin n), (∀ j d, ∑ i ∈ S, |arr Y l j d i| ≤ 8) ∧
    ∀ b : Base ι, (∀ j d, |b j d| ≤ B) →
      ‖∫ v, active (arr Y l) b S r t u v ∂rows ν hw α‖ ≤ exp (-G)

theorem imag_budget (xp : 0 < x) (eq : x^2 = Dsize n p)
    (bp : 0 ≤ Z) (en : Energy Y) (l : Labels ι p)
    (cost : (∑ j, |t j|) * x ≤ C*y₀*K) :
    ∑ j, jointFee (arr Y l) Z t j ≤ (C*(Z+32)^3)*y₀*K*x^5 := by
  have one := size_lb (n:=n) (p:=p)
  have dp : 0 ≤ Dsize n p := by linarith
  have total := slot_budget (by positivity : 0 ≤ 2*Dsize n p) en l
  refine (joint_sum bp (by positivity) total t).trans ?_
  have h : Z + 16*(2*Dsize n p) ≤ (Z+32)*x^2 := by rw [eq];nlinarith
  calc
    _ ≤ (∑ j,|t j|) * ((Z+32)*x^2)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) (by positivity)
    _ = ((∑ j,|t j|)*x)*((Z+32)^3*x^5) := by ring
    _ ≤ (C*y₀*K)*((Z+32)^3*x^5) :=
        mul_le_mul_of_nonneg_right cost (by positivity)
    _ = _ := by ring

instance prob_rows (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (α : Vec n) :
    IsProbabilityMeasure (rows ν hw α) := by unfold rows;infer_instance

/-- Conditional estimate for a concrete cubic polynomial in the scatter entries.
The set of active rows works for every frozen base in the indicated chart. -/
theorem fitted_decay
    (hv : ν = W₁ ∨ ν = W₂) (gap : Gap ν hw c) (ne : 2 ≤ n)
    (en : Energy Y) (l : Labels ι p)
    (cn : 0 < C) (cp : 0 < c₀) (kp : 1 ≤ K) (xp : 0 < x) (eq : x^2 = Dsize n p)
    (lo : c₀*K*x^3 ≤ y₀) (hi : y₀*K^198*x^9 ≤ H₁*(n:ℝ)^2)
    (rate : s = max (H*K^2*x^2/y₀^2) (H*K^6*x^2/(n:ℝ)))
    (sp : 0 < s) (su : s ≤ 1) (small : s*Dsize n p^2 ≤ Dsize n p)
    (lp : log (4*p) ≤ 2*Dsize n p)
    (fp : 0 ≤ f) (qp : 0 ≤ q) (qx : q ≤ f) (qr : q*K^4 ≤ 1) (bu : 1 ≤ B)
    (proj : ∀ i, f*v i^2 ≤ u i^2)
    (sec : a*n ≤ ∑ i, v i ^ 2) (four : ∑ i, v i ^ 4 ≤ a*n*(B*K^4)/2)
    (identity : s * (n*q) = H * (K^2*Dsize n p))
    (big : 4*log 4 ≤ a*H/(2*B)*(K^2*Dsize n p))
    (zp : 0 ≤ Z) (imag : (∑ j,|t j|)*x ≤ C*y₀*K)
    (real : (∑ j,|r j|)*(Z+16*8)^3 ≤ R*K^2)
    (tilt : ∑ i,(α i)^2 ≤ L * (K^2*Dsize n p))
    (chooseH : G + L + 1 ≤ c * (a*H/(2*B)) / 4)
    (chooseD : intCost * (R + 4*((C*(Z+32)^3)*H^2*max (1/c₀^3) H₁)) ≤ Dsize n p) :
    Decay ν hw α Y l r t u Z (G * (K^2*Dsize n p)) := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨S,cols,h⟩ := block_decay (T:=supportBill) (w:=jointFee (arr Y l) Z t)
    (A:=col Y) gap (by positivity : 0 < C*(Z+32)^3)
    cp kp xp dp np lo hi rate sp su small lp fp qp qx qr bu proj sec four identity big
    (col_nn Y) (col_cap Y) (col_sum en) (joint_nn zp _ _) (two_rows ne)
    (imag_budget xp eq zp en l imag) chooseH chooseD
  have sel := col_selected cols l
  refine ⟨S,sel,?_⟩
  intro b base
  have nn (j : Term ι n) : 0 ≤ upper (arr Y l) Z S r t j :=
    (norm_nonneg _).trans (local_bound base j (0 : Vec n))
  unfold rows
  rw [integral_eq hw hv, ← neg_mul]
  exact h (interaction (arr Y l) b S r t) (upper (arr Y l) Z S r t)
    (fun j => supp j.2) (phaseCoeff (arr Y l) b S t u) α _ (fun i _ => linear_kept _ _ _ _ _ i)
    local_meas (local_bound base) nn local_uses (fun j => card_supp j.2)
    (upper_sum zp sel r t) tilt real

end Cubic
end Uniform
end HD44.Six
