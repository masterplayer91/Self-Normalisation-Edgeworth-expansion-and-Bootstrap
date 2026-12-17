import DensityPDE
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open MeasureTheory ProbabilityTheory Set Real Filter Metric
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder

private theorem move_zero {p} (v:Params p) (s:Slot p) : move v s 0=v := by simp [move]

theorem slot_germ {p} {U:Set (Params p)} (ho:IsOpen U) {F G:Params p→ℝ} (eq:EqOn F G U)
    (j:Slot p) : EqOn (partialSlot j F) (partialSlot j G) U := by
  intro v hv
  have near : Tendsto (move v j) (𝓝 0) (𝓝 v) := by simpa only [move_zero] using (move_diff v j 0).continuousAt.tendsto
  have E:(fun t=>F (move v j t))=ᶠ[𝓝 (0:ℝ)](fun t=>G (move v j t)) :=
    by filter_upwards [near.eventually (show ∀ᶠ z in 𝓝 v,z∈U from ho.mem_nhds hv)] with x hx;exact eq hx
  simpa only [partialSlot,update_move] using E.deriv_eq

theorem derivative_germ {p} {U:Set (Params p)} (ho:IsOpen U) {F G:Params p→ℝ} (eq:EqOn F G U)
    (w:List (Slot p)) : EqOn (evalWord F w) (evalWord G w) U := by
  induction w with
  | nil=>exact eq
  | cons j w ih=>exact slot_germ ho ih j

theorem slot_differential {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ}
    (hf:ContDiffOn ℝ SmoothOrder F U) (j:Slot p) {v:Params p} (hv:v∈U) :
    partialSlot j F v=fderiv ℝ F v (basisDir j) := by
  have d: DifferentiableAt ℝ F v := (hf.contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp [SmoothOrder])
  have m:=move_diff v j 0
  rw [←move_zero v j] at d
  have q:=d.hasFDerivAt.comp_hasDerivAt 0 m
  simpa only [partialSlot,update_move,Function.comp_apply,move_zero] using q.deriv

theorem partial_smooth {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ} (hf:ContDiffOn ℝ SmoothOrder F U)
    (j:Slot p) : ContDiffOn ℝ SmoothOrder (partialSlot j F) U :=
  ((hf.fderiv_of_isOpen ho (by simp [SmoothOrder] : SmoothOrder+1≤SmoothOrder)).clm_apply contDiffOn_const).congr
    (fun _ h=>slot_differential ho hf j h)

theorem evalWord_smooth {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ} (hf:ContDiffOn ℝ SmoothOrder F U)
    (w:List (Slot p)) : ContDiffOn ℝ SmoothOrder (evalWord F w) U := by
  induction w with
  | nil=>exact hf
  | cons i w ih=>exact partial_smooth ho ih i

private theorem pair_diff {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ} (hf:ContDiffOn ℝ SmoothOrder F U)
    (j k:Slot p) {v:Params p} (hv:v∈U) :
    partialSlot j (partialSlot k F) v = fderiv ℝ (fderiv ℝ F) v (basisDir j) (basisDir k) := by
  let d:=(ContinuousLinearMap.apply ℝ ℝ (basisDir k))
  have E : EqOn (partialSlot k F) (d ∘ fderiv ℝ F) U:=fun _ h=>slot_differential ho hf k h
  rw [slot_germ ho E j hv]
  have h:=hf.fderiv_of_isOpen ho (by simp [SmoothOrder] : SmoothOrder+1≤SmoothOrder)
  have cs:ContDiffOn ℝ SmoothOrder (d ∘ fderiv ℝ F) U:= d.contDiff.comp_contDiffOn h
  rw [slot_differential ho cs j hv]
  have hf':DifferentiableAt ℝ (fderiv ℝ F) v := (h.contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp [SmoothOrder])
  rw [(d.hasFDerivAt.comp v hf'.hasFDerivAt).fderiv]
  rfl

theorem word_perm {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ} (hf:ContDiffOn ℝ SmoothOrder F U)
    {w w':List (Slot p)} (perm:List.Perm w w') : EqOn (evalWord F w) (evalWord F w') U := by
  induction perm with
  | nil=>exact fun _ _=>rfl
  | cons s h ih=>exact slot_germ ho ih s
  | swap i j w=>
    intro v hv
    have hw:=evalWord_smooth ho hf w
    change partialSlot j (partialSlot i _) v = partialSlot i (partialSlot j _) v
    rw [pair_diff ho hw j i hv,pair_diff ho hw i j hv]
    exact (hw.contDiffAt (ho.mem_nhds hv)).isSymmSndFDerivAt (by simp [SmoothOrder,minSmoothness]) _ _
  | trans a b ia ib=>exact ia.trans ib

theorem along_d {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ} (hf:ContDiffOn ℝ SmoothOrder F U)
    (j:Slot p) {v:Params p} (hv:v∈U) :
    HasDerivAt (fun t=>F (move v j t)) (partialSlot j F v) 0 := by
  rw [slot_differential ho hf j hv]
  have d:=((hf.contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp [SmoothOrder])).hasFDerivAt
  rw [←move_zero v j] at d
  simpa only [Function.comp_apply,move_zero] using d.comp_hasDerivAt 0 (move_diff v j 0)

private theorem coord_d {p} (v:Params p) (j k:Slot p) :
    HasDerivAt (fun t=>move v j t k) (if j=k then 1 else 0) 0 := by
  by_cases e:j=k
  · subst k;simpa only [←update_move,Function.update_self,if_pos rfl] using (hasDerivAt_id (0:ℝ)).const_add (v j)
  · simpa [←update_move,Function.update_of_ne (Ne.symm e),e] using hasDerivAt_const (0:ℝ) (v k)

theorem word_append {p} (F:Params p→ℝ) (w s:List (Slot p)) :
    evalWord (evalWord F s) w=evalWord F (w++s) := by
  induction w with
  | nil=>rfl
  | cons i w ih=>simp only [evalWord,List.cons_append,ih]

def wordMultiplicity {p:ℕ} (k:Slot p) : List (Slot p)→ℕ
  | []=>0
  | j::w=>wordMultiplicity k w+if j=k then 1 else 0

/-- Euler multiplication by one coordinate under any ordered derivative.
The only combinatorial coefficient is the multiplicity of that coordinate. -/
theorem word_euler {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ} (hf:ContDiffOn ℝ SmoothOrder F U)
    (k:Slot p) (w:List (Slot p)) :
    EqOn (evalWord (fun v=>v k*partialSlot k F v) w)
      (fun v=>v k*partialSlot k (evalWord F w) v + (wordMultiplicity k w:ℝ)*evalWord F w v) U := by
  induction w with
  | nil=>intro v _;simp [evalWord,wordMultiplicity]
  | cons j w ih=>
    intro v hv
    let G:=evalWord F w
    have hG:=evalWord_smooth ho hf w
    have dG:=along_d ho hG j hv
    have dk:=along_d ho (partial_smooth ho hG k) j hv
    have d:=((coord_d v j k).mul dk).add (dG.const_mul (wordMultiplicity k w:ℝ))
    have pe:=slot_germ ho ih j hv
    change partialSlot j (evalWord _ w) v=_
    rw [pe]
    change deriv (fun t:ℝ=>atSlot v j t k*partialSlot k G (atSlot v j t)+(wordMultiplicity k w:ℝ)*G (atSlot v j t)) 0=_
    simp only [atSlot,update_move]
    rw [d.deriv,move_zero]
    have comm:=word_perm ho hG (List.Perm.swap k j []) hv
    change partialSlot j (partialSlot k G) v=partialSlot k (partialSlot j G) v at comm
    change _=v k*partialSlot k (partialSlot j G) v+(wordMultiplicity k (j::w):ℝ)*partialSlot j G v
    rw [comm,wordMultiplicity]
    by_cases e:j=k
    · subst k;simp [G];ring
    · simp [e,G]

end SelfNormalized.GrowingGaussian
