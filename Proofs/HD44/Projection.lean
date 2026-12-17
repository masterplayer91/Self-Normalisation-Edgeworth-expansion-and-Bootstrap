import HD44.Frequency
import HD44.Selection
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

/-- x is the projection of the core rows. y is the projection used by
the fitted law. On H the projections are allowed to differ arbitrarily. -/
theorem projection_energy (x y : Fin n → ℝ) (H : Finset (Fin n))
    (agree : ∀ i, i ∉ H → y i = x i)
    (qp : 0 ≤ u) (qt : u ≤ t^2) (qr : u ≤ r)
    (en : L ≤ ∑ i, x i^2) (four : ∑ i,x i^4 ≤ M)
    (rp : 0 < r) :
    u*(L-r*M-H.card/(4*r)) ≤ ∑ i,min 1 ((t*y i)^2) := by
  have h (i) : u * (x i^2 - r*x i^4 - (if i ∈ H then 1/(4*r) else 0)) ≤
      min 1 ((t*y i)^2) := by
    have v : x i^2-r*x i^4 ≤ 1/(4*r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (1-2*r*x i^2)]
    by_cases hi : i ∈ H
    · rw [if_pos hi]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos qp (sub_nonpos.mpr v)) (by positivity)
    rw [if_neg hi,sub_zero,agree i hi,mul_pow]
    apply le_min
    · refine (mul_le_mul_of_nonneg_left v qp).trans ?_
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) qp).trans
      (mul_le_mul_of_nonneg_right qt (sq_nonneg _))
  apply le_trans _ (sum_le_sum (s:=univ) (fun i _ => h i))
  rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,←mul_sum,←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  apply mul_le_mul_of_nonneg_left _ qp
  exact sub_le_sub (sub_le_sub en (mul_le_mul_of_nonneg_left four rp.le)) le_rfl

open Wild45 (Weight W₁ W₂)
open Sel (block)
variable {J : Type*} [Fintype J] {w : J → ℝ} {T : J → block n}
  {ν : ProbabilityMeasure ℝ} {hw : Weight ν}

/-- Only linear coefficients of active rows are fixed. In particular all
higher coefficients are free to depend on the frozen observations. -/
theorem on_block (hc : contracts ν hw c) (cp : 0 < c) (cu : c ≤ 1)
    {F : J → (Fin n → ℝ) → ℂ} {y α : Fin n → ℝ} {S : block n}
    {a : Fin n → Fin 6 → ℝ} {U : J → ℝ}
    (proj : ∀ i ∈ S, a i 0 = t*y i)
    (active : L ≤ ∑ i ∈ S,min 1 ((t*y i)^2))
    (inc : ∑ i, α i ^2 ≤ K)
    (Fm : ∀ j, Measurable (F j)) (Fb : ∀ j x, ‖F j x‖ ≤ U j)
    (Un : ∀ j, 0 ≤ U j) (Ss : J → block n) (Fs : ∀ j, Uses (Ss j) (F j))
    (Sd : ∀ j,(Ss j).card ≤ 3) (B : ∑ j,U j ≤ R) :
    ‖transform ν hw α a F‖ ≤ exp (K - c*L + intCost*R) := by
  have a1 : L ≤ ∑ i, powerLoss (a i) := by
    refine active.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ S) (fun i _ _ => by unfold powerLoss; positivity)))
    exact le_of_eq (sum_congr rfl (fun i hi => by unfold powerLoss; rw [proj i hi]))
  refine (frequency hc cp cu α a Fm Fb Un Ss Fs Sd).trans (exp_le_exp.mpr ?_)
  exact add_le_add (sub_le_sub inc (mul_le_mul_of_nonneg_left a1 cp.le))
    (mul_le_mul_of_nonneg_left B (by unfold intCost; positivity))

def blockEstimate (ν : ProbabilityMeasure ℝ) (hw : Weight ν)
    (S : block n) (t : ℝ) (y : Fin n → ℝ) (K B R z : ℝ) (J : Type*) [Fintype J] :=
  ∀ {α : Fin n → ℝ} {a : Fin n → Fin 6 → ℝ} {U : J → ℝ} {F : J → (Fin n → ℝ) → ℂ}
    (Ss : J → block n),
    (∀ i ∈ S, a i 0 = t*y i) → (∑ i, α i ^2 ≤ K) →
    (∀ j, Measurable (F j)) → (∀ j x, ‖F j x‖ ≤ U j) → (∀ j, 0 ≤ U j) →
    (∀ j, Uses (Ss j) (F j)) → (∀ j,(Ss j).card ≤ 3) →
    (∑ j,U j ≤ B+4*R) → ‖transform ν hw α a F‖ ≤ exp (-z)

theorem for_both [NeZero p] {A : Fin p → Fin n → ℝ}
    (h₁ : contracts W₁ Wild45.weight1 c) (h₂ : contracts W₂ Wild45.weight2 c)
    (cp : 0 < c) (cu : c ≤ 1)
    (x y : Fin n → ℝ) (H : block n) (agree : ∀ i, i ∉ H → y i = x i)
    (qp : 0 ≤ u) (qt : u ≤ t^2) (qr : u ≤ r)
    (en : L ≤ ∑ i, x i^2) (four : ∑ i,x i^4 ≤ M) (rp : 0 < r)
    (sp : 0 ≤ s) (su : s ≤ 1)
    (big : 4*log 4 ≤ s * (u*(L-r*M-H.card/(4*r))))
    (an : ∀ j i, 0 ≤ A j i) (au : ∀ j i, A j i ≤ 1/2)
    (cols : ∀ j, s*(2*∑ i,A j i) + log (4*p) ≤ b)
    (wn : ∀ j, 0 ≤ w j) (Rp : 0 < R)
    (budget : ∑ j,w j * s^(T j).card ≤ R) {B z : ℝ}
    (power : K + intCost*(B+4*R) + z ≤ c*(s*(u*(L-r*M-H.card/(4*r)))/4)) :
    ∃ S : block n, (∀ j, ∑ i ∈ S,A j i ≤ b) ∧ Sel.cost T w S ≤ 4*R ∧
      blockEstimate W₁ Wild45.weight1 S t y K B R z J ∧
      blockEstimate W₂ Wild45.weight2 S t y K B R z J := by
  have energy := projection_energy x y H agree qp qt qr en four rp
  have big' := mul_le_mul_of_nonneg_left energy sp
  obtain ⟨S,act,cap,cost⟩ := Sel.select sp su (fun i => by positivity)
    (fun i => min_le_left ..) (big.trans big') an au cols wn Rp budget
  have low := (div_le_div_of_nonneg_right big' (by norm_num : (0:ℝ) ≤ 4)).trans act
  have aux {ν : ProbabilityMeasure ℝ} {hw : Weight ν} (hc : contracts ν hw c) :
      blockEstimate ν hw S t y K B R z J := by
    intro α a U F Ss proj inc Fm Fb Un Fs Sd bd
    apply (on_block hc cp cu proj low inc Fm Fb Un Ss Fs Sd bd).trans
    apply exp_le_exp.mpr; linarith
  exact ⟨S,cap,cost,aux h₁,aux h₂⟩

end HD44.Six
