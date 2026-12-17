import SixDerivative
import DirectionWord
open Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def chartJet (f:E→ℝ)(x u v:E)(i j:ℕ)(t s:ℝ):ℝ:=
  wordD (List.replicate i u ++ List.replicate j v) f (x+t • u+s • v)

/-- A true C⁶ score on a normalized chart generates all of the mixed
Taylor jets. This lemma makes no analyticity assumption. -/
theorem chartJet_regular (f:E→ℝ)(hf:ContDiff ℝ 6 f)(x u v:E):
    (∀i<3,∀j≤2,∀t s:ℝ, HasDerivAt (fun r=>chartJet f x u v i j r s)
        (chartJet f x u v (i+1) j t s) t) ∧
    (∀j<3,∀t s:ℝ, HasDerivAt (chartJet f x u v 3 j t)
        (chartJet f x u v 3 (j+1) t s) s) :=by
  let W(i j:ℕ):=wordD (List.replicate i u ++ List.replicate j v) f
  have hd(i j:ℕ)(h:i+j+1≤6):Differentiable ℝ (W i j):=by
    apply ContDiff.differentiable (n:=1) _ (by decide)
    apply word_smooth (k:=1)
    apply hf.of_le;simp only [List.length_append,List.length_replicate];exact_mod_cast (show 1+(i+j)≤6 by omega)
  constructor
  · intro i hi j hj t s
    have line:HasDerivAt (fun r:ℝ=>x+r • u+s • v) u t:=by
      simpa using (((hasDerivAt_id t).smul_const u).const_add x).add_const (s • v)
    exact (hd i j (by omega) _).hasFDerivAt.comp_hasDerivAt t line
  · intro j hj t s
    have line:HasDerivAt (fun r:ℝ=>x+t • u+r • v) v s:=by
      simpa using ((hasDerivAt_id s).smul_const v).const_add (x+t • u)
    have C:= commute_past u v 3 j (g:=f) (hf.of_le (by exact_mod_cast (show 3+j+1 ≤6 by omega)))
    have E:= (hd 3 j (by omega) _).hasFDerivAt.comp_hasDerivAt s line
    change HasDerivAt _ (W 3 (j+1) (x+t • u+s • v)) s
    change HasDerivAt _ (ddir v (W 3 j) (x+t • u+s • v)) s at E
    simpa only [W, C] using E

theorem chartJet_33 (f:E→ℝ)(hf:ContDiff ℝ 6 f)(x u v:E)(t s:ℝ):
    chartJet f x u v 3 3 t s=
      iteratedFDeriv ℝ 6 f (x+t • u+s • v) ![u,u,u,v,v,v] :=by
  unfold chartJet;rw [word_eval (List.replicate 3 u ++ List.replicate 3 v) (by simpa using hf)]
  change iteratedFDeriv ℝ 6 f _ _ = iteratedFDeriv ℝ 6 f _ _
  congr 1
  funext i;fin_cases i <;> rfl

theorem c6_tensor_remainder (g:F→ℝ)(p:E→F)(hg:ContDiff ℝ 6 g)(hp:ContDiff ℝ 6 p)
    (x u v:E){C B:ℝ}(C0:0≤C)
    (hgB:∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1,∀i≤6,
      ‖iteratedFDeriv ℝ i g (p (x+t • u+s • v))‖≤C)
    (hpB:∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1,∀ i : ℕ, (1 ≤ i) → (i ≤ 6) →
      ‖iteratedFDeriv ℝ i p (x+t • u+s • v)‖≤B^i):
    |tensorRem (chartJet (g ∘ p) x u v)|≤(720*C*B^6)*(‖u‖^3*‖v‖^3):=by
  have h:=chartJet_regular (g ∘ p) (hg.comp hp) x u v
  apply tensor_taylor _ (by positivity) (fun i hi j hj t _ s _=>h.1 i hi j hj t s)
    (fun j hj t _ s _=>h.2 j hj t s)
  intro t ht s hs
  rw [chartJet_33 _ (hg.comp hp)]
  exact mixed_six_comp g p hg hp _ u v (hgB t ht s hs) (hpB t ht s hs)
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.c6_tensor_remainder
