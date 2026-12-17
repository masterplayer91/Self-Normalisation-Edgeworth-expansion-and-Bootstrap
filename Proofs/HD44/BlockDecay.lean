import HD44.SelectedIntegral
import HD44.FrequencyBill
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

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]

theorem loss_from_projection {u v : Fin n → ℝ} (xp : 0 ≤ x)
    (qp : 0 ≤ q) (qx : q ≤ x) (kp : 0 < K) (qr : q*K^4 ≤ 1) (bu : 1 ≤ B)
    (proj : ∀ i, x*v i^2 ≤ u i^2)
    (sec : a*N ≤ ∑ i, v i ^ 2) (four : ∑ i, v i ^ 4 ≤ a*N*(B*K^4)/2)
    (sp : 0 ≤ s) (rate : s * (N*q) = H * (K^2*D)) :
    a*H/(2*B)*(K^2*D) ≤ s * ∑ i,min 1 ((u i)^2) := by
  have g := projected xp (pow_pos kp 4) bu qp qx qr v v (fun i => le_rfl) sec four
  have l : (∑ i,min 1 (x*(v i)^2)) ≤ (∑ i,min 1 ((u i)^2)) :=
    sum_le_sum fun i _ => min_le_min le_rfl (proj i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.trans l) sp)
  apply le_of_eq
  calc
    _ = a/(2*B) * (H * (K^2*D)) := by ring
    _ = _ := by rw [←rate]; ring

/-- High-frequency bound conditional on the deterministic row and coefficient
estimates in Section 6.2. K = sqrt(k), x = sqrt(D), N = n. The last two
inequalities in the hypotheses specify the order of choosing H and then D. -/
theorem block_decay [NeZero p] {hw : Weight ν} (gap : Gap ν hw c)
    {u v : Fin n → ℝ} {A : Fin p → Fin n → ℝ} {T : ι → Sel.block n} {w : ι → ℝ}
    {c₀ H₁ G f : ℝ}
    (cn : 0 < C) (cp : 0 < c₀) (kp : 1 ≤ K) (xp : 0 < x) (dp : 0 < D) (np : 0 < N)
    (lo : c₀*K*x^3 ≤ t) (hi : t*K^198*x^9 ≤ H₁*N^2)
    (rate : s = max (H*K^2*x^2/t^2) (H*K^6*x^2/N))
    (sp : 0 < s) (su : s ≤ 1) (small : s*D^2 ≤ D) (lp : log (4*p) ≤ 2*D)
    (fp : 0 ≤ f) (qp : 0 ≤ q) (qx : q ≤ f) (qr : q*K^4 ≤ 1) (bu : 1 ≤ B)
    (proj : ∀ i, f*v i^2 ≤ u i^2)
    (sec : a*N ≤ ∑ i, v i ^ 2) (four : ∑ i, v i ^ 4 ≤ a*N*(B*K^4)/2)
    (identity : s * (N*q) = H * (K^2*D))
    (big : 4*log 4 ≤ a*H/(2*B)*(K^2*D))
    (an : ∀ j i, 0 ≤ A j i) (au : ∀ j i, A j i ≤ 1/2) (cap : ∀ j, ∑ i,A j i ≤ D^2)
    (wn : ∀ j, 0 ≤ w j) (two : ∀ j, 2 ≤ (T j).card)
    (mass : ∑ j,w j ≤ C*t*K*x^5)
    (chooseH : G + L + 1 ≤ c * (a*H/(2*B)) / 4)
    (chooseD : intCost * (r + 4*(C*H^2*max (1/c₀^3) H₁)) ≤ D) :
    ∃ S : Sel.block n, (∀ j, ∑ i ∈ S,A j i ≤ 4*D) ∧
      ∀ (F : ι → Vec n → ℂ) (U : ι → ℝ) (Ss : ι → Sel.block n)
        (a : Fin n → Fin 6 → ℝ) (α : Fin n → ℝ) (b : ℝ),
      (∀ i ∈ S, a i 0 = u i) →
      (∀ j, Measurable (F j)) → (∀ j x, ‖F j x‖ ≤ U j) →
      (∀ j, 0 ≤ U j) → (∀ j, Uses (Ss j) (F j)) → (∀ j,(Ss j).card ≤ 3) →
      (∑ j,U j) ≤ b + Sel.cost T w S →
      (∑ i, (α i)^2) ≤ L * (K^2*D) → b ≤ r*K^2 →
      ‖∫ x, integrand (activeWave S a) F univ (fun _ => 1) x
         ∂indRows (fun i => tiltedW ν hw (α i))‖ ≤
        exp (-G * (K^2*D)) := by
  have kp' : 0 < K := by linarith
  have tp : 0 < t := lt_of_lt_of_le (by positivity) lo
  have loss := loss_from_projection fp qp qx kp' qr bu proj sec four sp.le identity
  obtain ⟨S,cols,work⟩ := select_and_integrate gap sp.le su small lp (big.trans loss)
    an au cap wn two mass (by positivity)
  refine ⟨S,cols,?_⟩
  intro F U Ss a' α b lead fm fb un fs sd bound paid real
  refine (work F U Ss a' α b lead fm fb un fs sd bound).trans (exp_le_exp.mpr ?_)
  have bill' := uniform_bill cp cn.le kp xp np lo hi rate
  unfold bill at bill'
  have nn : 0 ≤ intCost := by unfold intCost; positivity
  have paid' := mul_le_mul_of_nonneg_left (add_le_add real
    (mul_le_mul_of_nonneg_left bill' (by norm_num : (0:ℝ) ≤ 4))) nn
  have p1 := mul_le_mul_of_nonneg_right chooseD (sq_nonneg K)
  have p2 := mul_le_mul_of_nonneg_right chooseH (show 0 ≤ K^2*D by positivity)
  have p3 := mul_le_mul_of_nonneg_left loss gap.1.le
  linarith only [p1,p2,p3,paid,paid']

end Uniform
end HD44.Six
