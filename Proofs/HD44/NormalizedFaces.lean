import HD44.AtomSum
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

theorem atom_moment (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M) (ax : Axis n α A) :
    (∫ x,|poly α (clip n x)|^3 ∂(P:Measure (Vec p))) ≤ (4*M*A^3)*(mu n p ^2)^3 := by
  let μ := (P:Measure (Vec p))
  let f := fun (e : Index p) (x : Vec p) =>
    |ax.w e| * ((mu n p ^2)^3 * (∑ j ∈ supp e, x j ^6))
  have i (e : Index p) : Integrable (f e) μ :=
    ((integrable_finset_sum _ (fun j _ => mom.int6 j)).const_mul _).const_mul _
  have c : Integrable (fun x => |poly α (clip n x)|^3) μ := by
    apply int_bdd μ (((poly_meas α).comp clip_meas).abs.pow_const _) (V:=A^3)
    intro v
    rw [Function.comp_apply,abs_of_nonneg (by positivity : 0 ≤ |poly α (clip n v)| ^3)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (atom_cap ax v)) 3
  have g := integral_mono c ((integrable_finset_sum (liftIndices p 4)
    (fun e _ => i e)).const_mul (A^2)) (atom_cube ax)
  rw [integral_const_mul,integral_finset_sum _ (fun e _ => i e)] at g
  have y (e : Index p) (he : e ∈ liftIndices p 4) :
      (∫ x,f e x ∂μ) ≤ |ax.w e| * ((mu n p ^2)^3*(4*M)) := by
    unfold f μ
    rw [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun j _ => mom.int6 j)]
    have u := sum_le_sum (s:=supp e) fun j _ => mom.mom6 j
    rw [sum_const,nsmul_eq_mul] at u
    have v := u.trans (mul_le_mul_of_nonneg_right
      (show ((supp e).card:ℝ) ≤ 4 by exact_mod_cast supp_le he) mn)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (by positivity)) (abs_nonneg _)
  have z := sum_le_sum y
  rw [←sum_mul] at z
  have w := z.trans (mul_le_mul_of_nonneg_right ax.l1 (by positivity))
  exact g.trans ((mul_le_mul_of_nonneg_left w (sq_nonneg A)).trans_eq (by ring))

/-- The intercept is measured after centering the truncated entries.
The remaining constraints on a face involve only coefficient arrays. -/
structure Normalized (n : ℕ) (P : RowLaw p) (A : ℝ) : Prop where
  one : 1 ≤ A
  total : ∑ r,|d.w r| ≤ A
  number : (d.count:ℝ) ≤ exp (A*Dsize n p)
  center : ∀ r, |d.shift r + n*(∫ v,d.row n r v ∂(P:Measure (Vec p)))| ≤ A
  axes : ∀ r, Nonempty (Axis n (d.a r) A)

def normCost (A M : ℝ) := A+4*M*A^3

theorem scale_of_normalized (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (h : d.Normalized n P A) (j : Fin p) : d.Scale n P j (normCost A M) := by
  have an := zero_le_one.trans h.one
  have g : A ≤ normCost A M := le_add_of_nonneg_right (by positivity)
  have dp := size_lb (n:=n) (p:=p)
  refine ⟨h.one.trans g,⟨h.total.trans g,?_,?_⟩,h.number.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right g (zero_le_one.trans dp))),fun r => (h.center r).trans g,?_,?_⟩
  · intro r;obtain ⟨ax⟩ := h.axes r
    rw [ax.eq,ax.low _ (by rw [degree_single];decide),zero_mul]
  · intro r;obtain ⟨ax⟩ := h.axes r
    have cp := cut_pos (n:=n) (p:=p)
    have m : 0 ≤ mass n (d.a r) := sum_nonneg fun _ _ => by positivity
    exact (le_mul_of_one_le_left m dp).trans ((atom_mass ax).trans g)
  · intro r v;obtain ⟨ax⟩ := h.axes r
    exact (atom_cap ax v).trans g
  · intro r;obtain ⟨ax⟩ := h.axes r
    exact (atom_moment mn mom ax).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left an) (by positivity))

def PolynomialFaces (P : RowLaw p) (A : ℝ) (F : Faces n p) :=
  ∀ j, ∃ d : Cubic p, d.Normalized n P A ∧ F j = d.face

theorem scale_faces (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (h : PolynomialFaces P A F) : FacesOfScale P (normCost A M) F := by
  intro j
  obtain ⟨d,e,f⟩ := h j
  exact ⟨d,d.scale_of_normalized mn mom e j,f⟩

theorem polynomial_thin (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (h : PolynomialFaces P A F)
    (small : goalRate n p < min 1 (range M (normCost A M) T b ρ)) (j : Fin p) :
    Thin P (guard q T F j) 1 (stripFee T M b ρ (price (normCost A M) T)) :=
  cubic_thin mn bp ru law loc (scale_faces mn law.mom h) small j

end Cubic
end Osc
end HD44.Six
