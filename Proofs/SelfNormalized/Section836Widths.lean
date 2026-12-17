import SelfNormalized.Section836Block
import SelfNormalized.Section836Disturbance
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
open Base
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {Q : ProbabilityMeasure (Fin p → ℝ)}
variable {F : Matrix (Fin p) (Fin p) ℝ}
variable {b f h a q c l u e T U R r₀ C₀ : ℝ}
variable {N : (Fin n → ℝ) → ℝ}

def halfWidth (D C a h f b : ℝ) (x : Rows n p) (j : Fin p) :=
  ((a^2*(C*colRisk D x j))/D^2+(h/2/f)^2+b)/a

theorem width_strict (dp : 0 < D) (bp : 0 < b) (ap : 0 < a)
    (x : Rows n p) (j : Fin p) :
    a^2*(C*colRisk D x j)+D^2*(h/2/f)^2 <
      D^2*(a*halfWidth D C a h f b x j) := by
  unfold halfWidth
  rw [mul_div_cancel₀ _ ap.ne']
  rw [mul_add,mul_add,mul_div_cancel₀ _ (sq_pos_of_pos dp).ne']
  exact lt_add_of_pos_right _ (by positivity)

theorem narrow [NeZero n] (dd : 1 ≤ D) (lb : 1 ≤ L) (cl : C < L)
    (rb : D^3/n ≤ b) (j : Fin p)
    (hj : j ∈ ordinarySet (schedule L 10) (feeCol (D^3/(n:ℝ)^2) b x)) :
    C*colRisk D x j < D^2 := by
  have dp := zero_lt_one.trans_le dd
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have p : 0 < colRisk D x j := by unfold colRisk rowFourth;positivity
  have g : colRisk D x j ≤ feeCol (D^3/(n:ℝ)^2) b x j := by
    unfold colRisk feeCol
    linarith only [rb]
  have h := ordinary_keep hj
  have l0 := zero_le_one.trans lb
  have u : L ≤ schedule L 10 1 := le_mul_of_one_le_right l0 (one_le_pow₀ (by simp))
  exact (mul_lt_mul_of_pos_right cl p).trans_le
    ((mul_le_mul u g p.le (l0.trans u)).trans (h.trans (one_le_pow₀ dd)))

theorem impulse_exception [NeZero n] [NeZero p] {α : ℝ} {ω : Fin p → ℝ}
    (wt : boundedWeights ν B) (match3 : (∫ z,z^3 ∂(ν:Measure ℝ)) = 1)
    (kn : 0 ≤ K) (ow : ∀ j,tensorWeight w j ≤ ω j)
    (d0 : D = logSize n p)
    (small : bill (D^3/n) K (D^3/(n:ℝ)^2) ω x ≤ b) (tiny : 16*b ≤ 1)
    (bp : 0 < b) (ln : 0 ≤ l) (ld : l ≤ D) (aa : α^2*l ≤ A) (ap : 0 < A)
    (fp : 0 < f) (h0 : f*(6*√(markCharge B A*b/D)) ≤ h/2)
    (E : Set (Fin n → ℝ)) (bad : (sample ν n).real E ≤ 22*(D^3/n)) :
    let N := fun v => f*impulse w l α x v
    ∃ E' : Set (Fin n → ℝ), E ⊆ E' ∧ (sample ν n).real E' ≤ 26*(D^3/n) ∧
      ∀ v ∉ E', |N v| ≤ h/2 := by
  have t := impulse_tail w wt match3 kn ow small tiny bp ln ld aa ap d0
  refine ⟨E ∪ {v | 6*√(markCharge B A*b/D) ≤ |impulse w l α x v|},
    Set.subset_union_left,(measureReal_union_le ..).trans ((add_le_add bad t).trans ?_),?_⟩
  · linarith
  intro v hv
  have j : |impulse w l α x v| ≤ 6*√(markCharge B A*b/D) :=
    le_of_not_ge (fun z => hv (Or.inr z))
  rw [abs_mul,abs_of_pos fp]
  exact (mul_le_mul_of_nonneg_left j fp.le).trans h0
#print axioms impulse_exception
end OrdinaryWildThreeHalves.Calibration.Endpoints
