import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
open Function
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def ddir (a:E)(f:E→ℝ)(x:E):ℝ:=fderiv ℝ f x a
def wordD : List E → (E→ℝ)→(E→ℝ)
 | [], f=>f
 | a::w,f=>ddir a (wordD w f)

theorem dir_smooth {k:ℕ}(a:E){f:E→ℝ}(hf:ContDiff ℝ (k+1:ℕ) f):
    ContDiff ℝ k (ddir a f):=by
  unfold ddir;exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem word_smooth {k:ℕ}(w:List E){f:E→ℝ}(hf:ContDiff ℝ (k+w.length:ℕ) f):
    ContDiff ℝ k (wordD w f):=by
  induction w generalizing k with
  | nil=>simpa [wordD] using hf
  | cons a w ih=>
    exact dir_smooth a (ih (k:=k+1) (by convert hf using 1; congr 1 <;> simp only [List.length_cons] <;> omega))

theorem dir_dir_comm (v w:E){f:E→ℝ}(hf:ContDiff ℝ 2 f):
    ddir v (ddir w f) = ddir w (ddir v f) :=by
  funext x
  have h: Differentiable ℝ (fderiv ℝ f):=(hf.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  have H(a b:E):ddir a (ddir b f) x=fderiv ℝ (fderiv ℝ f) x a b :=by
    unfold ddir
    rw [fderiv_clm_apply (h x) (differentiableAt_const b)]
    simp
  rw [H,H]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem commute_past (a b:E)(i j:ℕ){g:E→ℝ}(hg:ContDiff ℝ (i+j+1:ℕ) g):
    ddir b (wordD (List.replicate i a ++ List.replicate j b) g)=
    wordD (List.replicate i a ++ List.replicate (j+1) b) g:=by
  induction i with
  | zero=>simp [List.replicate_succ,wordD]
  | succ i ih=>
    have q : ContDiff ℝ 2 (wordD (List.replicate i a ++ List.replicate j b) g):=by
      apply word_smooth; simpa [Nat.add_comm, Nat.add_left_comm,Nat.add_assoc, Nat.succ_eq_add_one] using hg
    have ih' := ih (hg.of_le (by exact_mod_cast (show i+j+1≤(i+1)+j+1 by omega)))
    change ddir b (ddir a (wordD (List.replicate i a ++ List.replicate j b) g)) =
      ddir a (wordD (List.replicate i a ++ List.replicate (j+1) b) g)
    rw [dir_dir_comm b a q, ih']

def wordv (w:List E):Fin w.length→E:=w.get
theorem word_eval (w:List E){f:E→ℝ}(hf:ContDiff ℝ w.length f)(x:E):
    wordD w f x=iteratedFDeriv ℝ w.length f x (wordv w):=by
  induction w generalizing x with
  | nil=>rfl
  | cons a w ih=>
    have h:=hf.differentiable_iteratedFDeriv (m:=w.length) (by exact_mod_cast (Nat.lt_succ_self w.length))
    let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin w.length=>E) ℝ (wordv w)
    have hw:wordD w f=ev ∘ iteratedFDeriv ℝ w.length f :=by
      funext y;exact ih (hf.of_le (by exact_mod_cast (Nat.le_succ w.length))) y
    change fderiv ℝ (wordD w f) x a=_
    rw [hw,fderiv_comp x ev.differentiableAt (h x), ev.fderiv];rfl
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.word_eval
#print axioms SelfNormalized.EmpiricalCalibration.commute_past
