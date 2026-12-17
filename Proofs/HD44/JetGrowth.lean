import HD44.TiltDeriv
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

def Safe (B : ℝ) (us : List (Vec p)) := ∀ u ∈ us, dot u u ≤ B

theorem cauchy_dot (h1 : dot g g ≤ B) (h2 : dot h h ≤ B) : |dot g h| ≤ B := by
  have u := dot_nn (g+h)
  have v := dot_nn (g-h)
  rw [dot_add,dot_sym g (g+h),dot_add,dot_sym h (g+h),dot_add,dot_sym h g] at u
  rw [dot_sub,dot_sym g (g-h),dot_sub,dot_sym h (g-h),dot_sub,dot_sym h g] at v
  rw [abs_le];constructor <;> linarith

/-- Finite sums of moments multiplied by linear forms. The indices keep
track of total degree and an upper bound for the absolute coefficient sum. -/
inductive Span (E : Set (Vec p)) (B : ℝ) : ℕ → (Vec p → ℝ) → ℝ → Prop
| atom {us} (s : Safe B us) : Span E B us.length (rawJet E us) 1
| pad {n f A} (s : Span E B n f A) : Span E B (n+1) f A
| add {n f g A C} (s : Span E B n f A) (t : Span E B n g C) :
    Span E B n (fun z => f z + g z) (A+C)
| mul {n f A} (c : ℝ) (s : Span E B n f A) :
    Span E B n (fun z => c*f z) (|c| * A)
| lin {n f A} (g : Vec p) (u : dot g g ≤ B) (s : Span E B n f A) :
    Span E B (n+1) (fun z => dot g z*f z) A

theorem Span.nn (s : Span E B k f A) : 0 ≤ A := by
  induction s <;> first | assumption | positivity

def stepCost (B : ℝ) (k : ℕ) := 2 + k*B
def slope (h : Vec p) (f : Vec p → ℝ) (z : Vec p) :=
  deriv (fun t : ℝ => f (z+t • h)) 0

theorem certified (fh : Span E B k f A) (hh : dot h h ≤ B) :
    (∀ z,HasDerivAt (fun t : ℝ => f (z+t • h)) (slope h f z) 0) ∧
    ∃ C, Span E B (k+1) (slope h f) C ∧ C ≤ stepCost B k*A := by
  have bn := (dot_nn h).trans hh
  suffices ∃ f' C, (∀ z,HasDerivAt (fun t : ℝ => f (z+t • h)) (f' z) 0) ∧
      Span E B (k+1) f' C ∧ C ≤ stepCost B k*A by
    obtain ⟨f',C,v,m,u⟩ := this
    have eq : slope h f = f' := funext fun z => (v z).deriv
    rw [eq];exact ⟨v,C,m,u⟩
  induction fh with
  | @atom us s =>
    have vh : Safe B (h::us) := by
      intro u hu;rcases List.mem_cons.mp hu with rfl|r;exact hh;exact s u r
    refine ⟨_,_,?_,(Span.atom (E:=E) vh).add
      ((Span.lin h hh (Span.atom s)).mul (-1)),?_⟩
    · intro z; simpa only [sub_eq_add_neg,neg_one_mul] using diff_rawJet E us z h
    · unfold stepCost;rw [abs_neg,abs_one];nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) us.length) bn]
  | @pad n f A s ih =>
    obtain ⟨g,C,hg,mg,cg⟩ := ih
    refine ⟨g,C,hg,mg.pad,cg.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ s.nn
    unfold stepCost;push_cast;nlinarith
  | @add n f g A C s t ih ik =>
    obtain ⟨v,L,hv,mv,cv⟩ := ih
    obtain ⟨w,R,hw,mw,cw⟩ := ik
    exact ⟨_,_,fun z => (hv z).add (hw z),mv.add mw,by linarith⟩
  | @mul n f A c s ih =>
    obtain ⟨v,L,hv,mv,cv⟩ := ih
    exact ⟨_,_,fun z => (hv z).const_mul c,mv.mul c,
      (mul_le_mul_of_nonneg_left cv (abs_nonneg c)).trans_eq (by ring)⟩
  | @lin n f A g u s ih =>
    obtain ⟨v,L,hv,mv,cv⟩ := ih
    refine ⟨_,_,?_,((s.mul (dot g h)).pad.pad).add (mv.lin g u),?_⟩
    · intro z
      have e : HasDerivAt (fun t : ℝ => dot g (z+t • h)) (dot g h) 0 := by
        have e (t : ℝ) : dot g (z+t • h) = dot g z + t*dot g h := by
          rw [dot_sym,dot_add,dot_left,dot_sym z,dot_sym h]
        simp_rw [e];simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (dot g h)).const_add (dot g z)
      simpa only [zero_smul,add_zero] using e.mul (hv z)
    · unfold stepCost at *;push_cast
      nlinarith only [cv,mul_le_mul_of_nonneg_right (cauchy_dot u hh) s.nn]

end Counts
end HD44.Six
