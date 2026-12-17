import HD44.PolynomialCore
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

structure Input (p : ℕ) where
  shift : ℝ
  a : Index p → ℝ

namespace Input
variable (u v : Input p)

def eval (u : Input p) (x : Rows n p) :=
  u.shift + ∑ l,poly u.a (clip n (x l))

def Centered (u : Input p) (P : RowLaw p) (n : ℕ) (A : ℝ) : Prop :=
  Nonempty (Axis n u.a A) ∧
    |u.shift + n*(∫ x,poly u.a (clip n x) ∂(P:Measure (Vec p)))| ≤ A

def combine (u v : Input p) (s : ℝ) : Input p :=
  ⟨u.shift+s*v.shift,fun e => u.a e+s*v.a e⟩

theorem linear (x : Vec p) (u v : Input p) (s : ℝ) :
    poly (combine u v s).a x = poly u.a x + s*poly v.a x := by
  simp only [poly,combine,add_mul,sum_add_distrib,mul_assoc,mul_sum]

theorem eval_combine (x : Rows n p) (u v : Input p) (s : ℝ) :
    (combine u v s).eval x = u.eval x + s*v.eval x := by
  simp only [eval,linear,sum_add_distrib,←mul_sum]
  simp only [combine];ring

theorem int_axis {α : Index p → ℝ} (h : Axis n α A) (P : RowLaw p) :
    Integrable (fun x => poly α (clip n x)) (P:Measure (Vec p)) :=
  int_bdd _ ((poly_meas α).comp clip_meas) (V:=A)
    (fun x => (le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (atom_cap h x))

theorem center_combine {u v : Input p} (hu : u.Centered P n A) (hv : v.Centered P n B)
    (hs : |s|=1) : (combine u v s).Centered P n (A+B) := by
  obtain ⟨⟨f⟩,a⟩ := hu
  obtain ⟨⟨g⟩,b⟩ := hv
  constructor
  · refine ⟨⟨fun e => f.w e+s*g.w e,by linarith [f.one,g.one],?_,?_,?_⟩⟩
    · refine (sum_le_sum (fun e _ => abs_add_le (f.w e) (s*g.w e))).trans ?_
      simp only [abs_mul,hs,one_mul,sum_add_distrib];exact add_le_add f.l1 g.l1
    · intro e he;simp [f.low e he,g.low e he]
    · intro e;simp only [combine,f.eq,g.eq];ring
  simp only [linear]
  rw [integral_add (int_axis f P) ((int_axis g P).const_mul _),integral_const_mul]
  let x := u.shift + n*(∫ y,poly u.a (clip n y) ∂(P:Measure (Vec p)))
  let y := v.shift + n*(∫ y,poly v.a (clip n y) ∂(P:Measure (Vec p)))
  have c : |x+s*y| ≤ A+B := by
    refine (abs_add_le _ _).trans (add_le_add a ?_)
    rw [abs_mul,hs,one_mul];exact b
  convert c using 2
  dsimp [x,y,combine];ring

end Input

def sgn1 : Fin 4 → ℝ := ![1,1,-1,-1]
def sgn2 : Fin 4 → ℝ := ![1,-1,1,-1]

def rotate (a b c : Input p) (l : Fin 4) :=
  (a.combine b (sgn1 l)).combine c (sgn2 l)

theorem rotate_center {a b c : Input p} (ha : a.Centered P n A)
    (hb : b.Centered P n A) (hc : c.Centered P n A) (l : Fin 4) :
    (rotate a b c l).Centered P n (3*A) := by
  rw [show 3*A = A+A+A by ring]
  exact Input.center_combine (Input.center_combine ha hb
    (s:=sgn1 l) (by fin_cases l <;> norm_num [sgn1])) hc
    (s:=sgn2 l) (by fin_cases l <;> norm_num [sgn2])

theorem polarization (a b c : Input p) (x : Rows n p) (w : ℝ) :
    (∑ l : Fin 4,(w*sgn1 l*sgn2 l/24)*(rotate a b c l |>.eval x)^3) =
    w*(a.eval x*b.eval x*c.eval x) := by
  simp [rotate,Input.eval_combine,Fin.sum_univ_succ,sgn1,sgn2]
  ring

end Cubic
end Osc
end HD44.Six
