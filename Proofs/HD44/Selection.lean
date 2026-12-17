import HD44.Selectors
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

namespace Sel
variable {J : Type*} [Fintype J] {f g : block n → ℝ} {T : J → block n} {w : J → ℝ}
theorem avg_add (f g : block n → ℝ) : avg s (fun S => f S + g S) = avg s f + avg s g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_mul (c : ℝ) (f : block n → ℝ) :
    avg s (fun S => c*f S) = c*avg s f := by
  unfold avg; rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm ..

theorem avg_sum (h : J → block n → ℝ) :
    avg s (fun S => ∑ j,h j S) = ∑ j,avg s (h j) := by
  simp only [avg,mul_sum];rw [sum_comm]

def cost (T : J → block n) (w : J → ℝ) (S : block n) :=
  ∑ j,w j * (if T j ⊆ S then 1 else 0)

theorem cost_expectation (s : ℝ) (T : J → block n) (w : J → ℝ) :
    avg s (cost T w) = ∑ j,w j * s^(T j).card := by
  unfold cost; rw [avg_sum (fun j S => w j * (if T j ⊆ S then 1 else 0))]
  simp_rw [avg_mul,incl]

theorem find (sp : 0 ≤ s) (su : s ≤ 1) (h : avg s f < 1) :
    ∃ S,f S < 1 := by
  by_contra! e
  apply not_le_of_gt h
  rw [← mass (n:=n) s]
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (e S) (pos sp su S)

theorem select [NeZero p] {d : Fin n → ℝ} {A : Fin p → Fin n → ℝ}
    (sp : 0 ≤ s) (su : s ≤ 1)
    (dn : ∀ i, 0 ≤ d i) (du : ∀ i, d i ≤ 1)
    (big : 4*log 4 ≤ s * ∑ i,d i)
    (an : ∀ j i, 0 ≤ A j i) (au : ∀ j i, A j i ≤ 1/2)
    (cols : ∀ j, s*(2*∑ i,A j i) + log (4*p) ≤ b)
    (wn : ∀ j, 0 ≤ w j) (rp : 0 < R)
    (budget : ∑ j,w j * s^(T j).card ≤ R) :
    ∃ S : block n, s*(∑ i,d i)/4 ≤ ∑ i ∈ S,d i ∧
      (∀ j, ∑ i ∈ S,A j i ≤ b) ∧ cost T w S ≤ 4*R := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  let m := s*(∑ i,d i)
  let g := fun S : block n => exp (m/4) * exp (-(∑ i ∈ S,d i))
  let h := fun (j : Fin p) (S : block n) => exp (-b) * exp (∑ i ∈ S,A j i)
  let q := fun S => (4*R)⁻¹ * cost T w S
  have eg : avg s g ≤ 1/4 := by
    unfold g;rw [avg_mul]
    refine (mul_le_mul_of_nonneg_left (lower sp su dn du) (exp_nonneg _)).trans ?_
    rw [← exp_add]
    refine (exp_le_exp.mpr (show m/4 + -m/2 ≤ -log 4 by unfold m;linarith)).trans_eq ?_
    rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 4),one_div]
  have eh (j) : avg s (h j) ≤ 1/(4*p) := by
    unfold h;rw [avg_mul]
    refine (mul_le_mul_of_nonneg_left (upper sp su (an j) (au j)) (exp_nonneg _)).trans ?_
    rw [←exp_add]
    refine (exp_le_exp.mpr (show -b+s*(2*∑ i,A j i) ≤ -log (4*p) by linarith [cols j])).trans_eq ?_
    rw [exp_neg,exp_log (by positivity),one_div]
  have eh' : avg s (fun S => ∑ j,h j S) ≤ 1/4 := by
    rw [avg_sum]
    refine (sum_le_sum fun j _ => eh j).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp <;> ring
  have eq : avg s q ≤ 1/4 := by
    unfold q;rw [avg_mul,cost_expectation]
    refine (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ (4*R)⁻¹)).trans_eq ?_
    field_simp <;> ring
  have all : avg s (fun S => g S + (∑ j,h j S) + q S) < 1 := by
    rw [avg_add,avg_add]; linarith
  obtain ⟨S,ok⟩ := Sel.find sp su all
  have cn : 0 ≤ cost T w S := by
    apply sum_nonneg; intro j _; exact mul_nonneg (wn j) (by split <;> norm_num)
  have hn (j) : 0 ≤ h j S := by unfold h; positivity
  have ht := sum_nonneg (s:=univ) (fun j _ => hn j)
  have qn : 0 ≤ q S := by unfold q; positivity
  have gn : 0 ≤ g S := by unfold g; positivity
  refine ⟨S,?_,?_,?_⟩
  · have v : g S ≤ 1 := by linarith
    unfold g at v;rw [←exp_add,exp_le_one_iff] at v
    exact sub_nonpos.mp (by simpa only [sub_eq_add_neg] using v)
  · intro j
    have v : h j S ≤ 1 := (single_le_sum (fun j _ => hn j) (mem_univ j)).trans (by linarith)
    unfold h at v;rw [←exp_add,exp_le_one_iff] at v
    linarith
  · have v : q S ≤ 1 := by linarith
    unfold q at v
    rwa [inv_mul_le_iff₀ (by positivity),mul_one] at v
end Sel

end HD44.Six
