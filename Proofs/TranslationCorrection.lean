import ExplicitPopulation
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-- Literal shifted Gaussian probability, with just p translation parameters. -/
def shiftProbability {p} (A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))(u:Vec p):ℝ:=
    ((Measure.pi fun _:Fin p=>gaussianReal 0 1) {g| (fun j=> (∑l,A j l*g l)+u j)∈B}).toReal

def shiftUpdates {p}(f:Vec p→ℝ):List (Fin p)→Vec p→ℝ
  | [],u=>f u
  | j::w,u=>deriv (fun t=>shiftUpdates f w (Function.update u j (u j+t))) 0

def locationParam {p}(u:Vec p):Params p:=Sum.elim u (fun _=>0)

theorem shiftToSource {p} (A:Matrix (Fin p) (Fin p) ℝ) (B:Set (Vec p))(w:List (Fin p))(u:Vec p):
    evalWord (gaussianBoundary A B) (w.map Sum.inl) (locationParam u)=shiftUpdates (shiftProbability A B) w u:=by
  induction w generalizing u with
  | nil=>simp [gaussianBoundary,locationParam,shiftProbability,evalWord,shiftUpdates]
  | cons j w ih=>
    have h (t:ℝ):Function.update (locationParam u) (Sum.inl j) (locationParam u (.inl j)+t)=
        locationParam (Function.update u j (u j+t)):=by
      ext a;cases a with
      | inl i=>
        by_cases e:i=j
        · subst i;simp [locationParam]
        · simp [locationParam,e]
      | inr i=>simp [locationParam]
    change deriv (fun t=> evalWord (gaussianBoundary A B) (w.map Sum.inl) (Function.update (locationParam u) (Sum.inl j) (locationParam u (.inl j)+t))) 0=_
    simp_rw [h,ih];rfl

theorem translationD_is_shift {p} (A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))(w:List (Fin p)):
    translationD A B w=shiftUpdates (shiftProbability A B) w 0:=by
  have z:locationParam (0:Vec p)=(0:Params p):=by ext j;cases j <;> rfl
  simpa only [z,translationD] using shiftToSource A B w 0

end SelfNormalized.RowCoefficient
