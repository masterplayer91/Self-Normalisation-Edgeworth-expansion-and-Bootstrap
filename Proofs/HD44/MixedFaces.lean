import HD44.PolarSlots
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

/-- The constant input 1 allows each term to have degree zero, one,
two or three. The labels need not be distinct. -/
structure Mixed (p : ℕ) where
  m : ℕ
  center : ℝ
  w : Fin m → ℝ
  u : Fin m → Input p
  v : Fin m → Input p
  z : Fin m → Input p

namespace Mixed
variable (g : Mixed p)

def face (x : Rows n p) :=
  g.center + (∑ i,g.w i*((g.u i).eval x*(g.v i).eval x*(g.z i).eval x)) / √(Dsize n p)

structure Bounds (n : ℕ) (P : RowLaw p) (A : ℝ) : Prop where
  one : 1 ≤ A
  total : ∑ i,|g.w i| ≤ A
  number : (g.m:ℝ) ≤ exp (A*Dsize n p)
  first : ∀ i,(g.u i).Centered P n A
  second : ∀ i,(g.v i).Centered P n A
  third : ∀ i,(g.z i).Centered P n A

abbrev card (g : Mixed p) := Fintype.card (Fin g.m × Fin 4)
def label (g : Mixed p) := (Fintype.equivFin (Fin g.m × Fin 4)).symm
def entry (e : Fin g.m × Fin 4) := rotate (g.u e.1) (g.v e.1) (g.z e.1) e.2
def wt (e : Fin g.m × Fin 4) := g.w e.1 * sgn1 e.2 * sgn2 e.2 / 24
def form : Cubic p := ⟨g.card,g.center,fun e => g.wt (g.label e),
  fun e => (g.entry (g.label e)).shift,fun e => (g.entry (g.label e)).a⟩

theorem to_face : (g.face : Rows n p → ℝ) = g.form.face := by
  funext x
  have e := g.label.sum_comp (fun b => g.wt b * (g.entry b).eval x ^ 3)
  rw [Fintype.sum_prod_type] at e
  simp only [entry,wt,polarization] at e
  exact congrArg (fun a => g.center + a/√(Dsize n p)) e.symm

theorem to_poly (h : g.Bounds n P A) : g.form.Normalized n P (3*A) := by
  have ge := h.one
  have y (e : Fin g.m × Fin 4) : (g.entry e).Centered P n (3*A) :=
    rotate_center (h.first e.1) (h.second e.1) (h.third e.1) e.2
  refine ⟨by linarith,?_,?_,fun r => (y (g.label r)).2,fun r => (y (g.label r)).1⟩
  · change (∑ l : Fin g.card,|g.wt (g.label l)|) ≤ _
    rw [g.label.sum_comp (fun e => |g.wt e|),Fintype.sum_prod_type]
    have a (i : Fin g.m) : (∑ l : Fin 4,|g.wt (i,l)|) ≤ |g.w i| := by
      simp [wt,Fin.sum_univ_succ,sgn1,sgn2,abs_div]
      linarith [abs_nonneg (g.w i)]
    exact (sum_le_sum fun i _ => a i).trans (by linarith [h.total])
  · have d := one_le_mul_of_one_le_of_one_le ge (size_lb (n:=n) (p:=p))
    have t : 4 ≤ exp (2*(A*Dsize n p)) := by
      rw [two_mul,exp_add]
      nlinarith [add_one_le_exp (A*Dsize n p)]
    change (Fintype.card (Fin g.m × Fin 4):ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    norm_num
    exact (mul_le_mul h.number t (by norm_num) (exp_nonneg _)).trans_eq
      (by rw [←exp_add];congr 1;ring)

end Mixed

def ProductFaces (P : RowLaw p) (A : ℝ) (F : Faces n p) :=
  ∀ j, ∃ g : Mixed p, g.Bounds n P A ∧ F j = g.face

theorem polynomial_of_mixed (h : ProductFaces P A F) : PolynomialFaces P (3*A) F := by
  intro j
  obtain ⟨g,u,e⟩ := h j
  exact ⟨g.form,g.to_poly u,e.trans g.to_face⟩

theorem mixed_thin (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (h : ProductFaces P A F)
    (small : goalRate n p < min 1 (range M (normCost (3*A) M) T b ρ)) (j : Fin p) :
    Thin P (guard q T F j) 1 (stripFee T M b ρ (price (normCost (3*A) M) T)) :=
  polynomial_thin mn bp ru law loc (polynomial_of_mixed h) small j

end Cubic
end Osc
end HD44.Six
