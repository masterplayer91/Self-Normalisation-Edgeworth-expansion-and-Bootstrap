import PrimitivePair
open MeasureTheory
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform bounds for all fixed directional words, as a smoothness seminorm. -/
def jetBound (i:ℕ)(H:ℝ)(f:E→ℝ):Prop:=
  ContDiff ℝ i f ∧ ∀w:List E,w.length ≤ i → ∀x, |wordD w f x|≤H*normWord w

theorem jet_of_frechet {i:ℕ}{H:ℝ}{f:E→ℝ}(hf:ContDiff ℝ i f)
    (bd:∀j ≤ i,∀x,‖iteratedFDeriv ℝ j f x‖≤H):jetBound i H f:=
  ⟨hf,fun w hw x=>word_bound w (hf.of_le (by exact_mod_cast hw)) x (bd _ hw x)⟩

/-- One primitive moment-matched residual reduces smoothness by precisely three
derivatives and multiplies its bound by the one-row third-order envelope. -/
theorem jet_primitive {i:ℕ}{H:ℝ}(h0:0≤H)(u s k:E){f:E→ℝ}(hf:jetBound (i+3) H f):
    jetBound i (H*primitiveCost u s k) (primitiveRem u s k f):=by
  have hf':=hf.1
  refine ⟨primitive_smooth (i:=i) u s k (hf'.of_le (by exact_mod_cast (show i+2 ≤ i+3 by omega))),?_⟩
  intro w hw x
  rw [primitive_word_comm w u s k (hf'.of_le (by exact_mod_cast (show w.length+2 ≤ i+3 by omega)))]
  have w0:0≤normWord w:=by rw [←prod_get_norm];positivity
  have smooth:ContDiff ℝ 3 (wordD w f):=word_smooth (k:=3) w
    (hf'.of_le (by exact_mod_cast (show 3+w.length ≤ i+3 by omega)))
  rw [mul_right_comm H]
  apply primitive_one_row_test u s k x smooth (mul_nonneg h0 w0)
  intro v hv y;rw [←word_append]
  have h:(v++w).length ≤ i+3:=by simp only [List.length_append];omega
  simpa [normWord,mul_left_comm,mul_comm,mul_assoc] using hf.2 _ h y

def iterRem : List (E×E×E)→(E→ℝ)→E→ℝ
 | [],f=>f
 | g::l,f=>primitiveRem g.1 g.2.1 g.2.2 (iterRem l f)

def listBudget (l:List (E×E×E)):ℝ:=(l.map (fun g=>primitiveCost g.1 g.2.1 g.2.2)).prod

theorem listBudget_nonneg (l:List (E×E×E)):0≤listBudget l:=by
  induction l with
  | nil=>simp [listBudget]
  | cons a l ih=>
    change 0≤primitiveCost a.1 a.2.1 a.2.2*listBudget l
    exact mul_nonneg (by unfold primitiveCost;positivity) ih

theorem iter_primitive_jet (l:List (E×E×E)){i:ℕ}{H:ℝ}(h0:0≤H){f:E→ℝ}(hf:jetBound (i+3*l.length) H f):
    jetBound i (H*listBudget l) (iterRem l f):=by
  induction l generalizing i with
  | nil=>simpa [iterRem,listBudget] using hf
  | cons a l ih=>
    have g:=ih (i:=i+3) (by convert hf using 1; simp only [List.length_cons];omega)
    have h:=jet_primitive (i:=i) (mul_nonneg h0 (listBudget_nonneg l)) a.1 a.2.1 a.2.2 g
    convert h using 1
    change H*(primitiveCost a.1 a.2.1 a.2.2*listBudget l)=H*listBudget l*primitiveCost a.1 a.2.1 a.2.2
    ring

/-- Any finite number of frozen independent primitive row updates.
Twelve derivatives suffice for four updates; the envelope is a product of
four separate third-moment quantities, not a twelfth moment. -/
theorem iter_primitive_bound (l:List (E×E×E)){H:ℝ}(h0:0≤H){f:E→ℝ}
    (hf:ContDiff ℝ (3*l.length:ℕ) f)(bd:∀j≤3*l.length,∀x,‖iteratedFDeriv ℝ j f x‖≤H)(x:E):
    |iterRem l f x|≤H*listBudget l:=by
  have e:=iter_primitive_jet l (i:=0) h0 (by simpa using jet_of_frechet hf bd)
  simpa [wordD,normWord] using e.2 [] (by simp) x

theorem four_primitive_bound (a b c d:E×E×E){H:ℝ}(h0:0≤H){f:E→ℝ}
    (hf:ContDiff ℝ 12 f)(bd:∀j≤12,∀x,‖iteratedFDeriv ℝ j f x‖≤H)(x:E):
    |iterRem [a,b,c,d] f x|≤H*
      (primitiveCost a.1 a.2.1 a.2.2*primitiveCost b.1 b.2.1 b.2.2*
       primitiveCost c.1 c.2.1 c.2.2*primitiveCost d.1 d.2.1 d.2.2):=by
  simpa [listBudget,mul_assoc] using iter_primitive_bound [a,b,c,d] h0 hf bd x
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.iter_primitive_bound
#print axioms SelfNormalized.EmpiricalCalibration.four_primitive_bound
