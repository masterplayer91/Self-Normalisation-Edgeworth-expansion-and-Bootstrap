import SelfNormalized.Section835Controls
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open WildCountSupport.Specification (correl)
variable {M κ : ℝ} {P : ProbabilityMeasure (Fin p → ℝ)}
def crossScore (P : ProbabilityMeasure (Fin p → ℝ)) (j k : Fin p) (x : Fin p → ℝ) :=
  x j*x k-correl P j k

def pairBad (P : ProbabilityMeasure (Fin p → ℝ)) (M D : ℝ) : Set (Rows n p) :=
  ⋃ j : Fin p, ⋃ k : Fin p, misses (crossScore P j k) M D

theorem cross_moment (data : dataClass P M κ K) (j k : Fin p) :
    let f := crossScore P j k
    let μ := (P:Measure (Fin p → ℝ))
    Integrable f μ ∧ Integrable (fun x => (f x)^2) μ ∧ (∫ x,f x ∂μ) = 0 ∧
      (∫ x,(f x)^2 ∂μ) ≤ M ∧ (correl P j k)^2 ≤ M := by
  intro f μ
  let g := fun x : Fin p → ℝ => x j*x k
  let c := correl P j k
  have gm : Measurable g := by unfold g;fun_prop
  have a : Integrable (fun x => (x j)^4) μ := (data.1 j).2.2.1
  have b : Integrable (fun x => (x k)^4) μ := (data.1 k).2.2.1
  have h (x) : g x ^2 ≤ ((x j)^4+(x k)^4)/2 := by
    unfold g;nlinarith only [sq_nonneg ((x j)^2-(x k)^2)]
  have s : Integrable (fun x => (g x)^2) μ := by
    refine ((a.add b).div_const 2).mono' (gm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h x
  have gi : Integrable g μ := by
    refine ((integrable_const (1:ℝ)).add s).mono' gm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖g x‖ ≤ 1+(g x)^2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (g x+1)],by nlinarith [sq_nonneg (g x-1)]⟩
  have w : (∫ x,g x ^2 ∂μ) ≤ M := by
    have u : Integrable (fun x => ((x j)^4+(x k)^4)/2) μ := (a.add b).div_const _
    refine (integral_mono s u h).trans ?_
    rw [integral_div,integral_add a b]
    exact (div_le_iff₀ (by norm_num)).mpr
      ((add_le_add (data.1 j).2.2.2 (data.1 k).2.2.2).trans_eq (by ring))
  have id : (fun x => f x^2) = (fun x => g x^2-2*c*g x+c^2) := by
    funext x; change (g x-c)^2 = _;ring
  have t : Integrable (fun x => g x^2-2*c*g x) μ := s.sub (gi.const_mul _)
  have ei : Integrable (fun x => f x^2) μ := by rw [id];exact t.add (integrable_const _)
  have e : (∫ x,f x ^ 2 ∂μ) = (∫ x,g x ^2 ∂μ)-c^2 := by
    rw [id,integral_add t (integrable_const _),integral_sub s (gi.const_mul _),
      integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    rw [show (∫ x,g x ∂μ) = c from rfl]
    ring
  have pos : 0 ≤ (∫ x,f x^2 ∂μ) := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨gi.sub (integrable_const _),ei,?_,e.le.trans ((sub_le_self _ (sq_nonneg _)).trans w),?_⟩
  · change (∫ x,g x-c ∂μ) = 0
    rw [integral_sub gi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    exact sub_self _
  change c^2 ≤ M
  linarith only [pos,e,w]

theorem pair_prob [NeZero n] [NeZero p] (data : dataClass P M κ K) (mn : 0 ≤ M) :
    (Base.sample P n).real (pairBad P M (logSize n p)) ≤ (4+M)/n := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have u (j k : Fin p) := cross_moment data j k
  have cost (j k : Fin p) := miss_price (n:=n) (p:=p) P (crossScore P j k)
    (by unfold crossScore;fun_prop) (u j k).1 (u j k).2.1 (u j k).2.2.1 (u j k).2.2.2.1 mn
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (sum_le_sum (fun j _ => (measureReal_iUnion_fintype_le _).trans
    (sum_le_sum (fun k _ => cost j k)))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  <;> ring
#print axioms pair_prob
end OrdinaryWildThreeHalves.Calibration.Endpoints
