import SelfNormalized.Section817BoxStrip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k:ℕ} {Ω:Type*} [MeasurableSpace Ω]

theorem move_faces (μ:Measure Ω) [IsProbabilityMeasure μ] (X:Ω→Vec k)
    (l u:Vec k) {d e:ℝ} (bd:∀j:Fin k,∀q:ℝ,μ.real {x| |X x j-q|≤2*d} ≤ e)
    (a b:ℝ) (ha:a≤2*d) (hb:-(2*d)≤b) :
    μ.real (X ⁻¹' rangeBox l u a) ≤ μ.real (X ⁻¹' rangeBox l u b) + k*(2*e) := by
  let face:=fun j:Fin k=>{x| |X x j-l j|≤2*d}∪{x| |X x j-u j|≤2*d}
  have e₁:μ.real (⋃j,face j) ≤ k*(2*e):=by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (sum_le_sum (g:=fun _=>e+e) (fun j _=>
      (measureReal_union_le ..).trans (add_le_add (bd j _) (bd j _)))).trans_eq ?_
    simp;ring
  have sub:X ⁻¹' rangeBox l u a ⊆ (X ⁻¹' rangeBox l u b) ∪ ⋃j,face j:=by
    rintro x ⟨lo,hi⟩
    by_cases h:x∈⋃j,face j
    · exact Or.inr h
    left
    have t(j:Fin k):2*d< |X x j-l j| ∧ 2*d< |X x j-u j|:=
      ⟨lt_of_not_ge (fun a=>h (mem_iUnion.mpr ⟨j,Or.inl a⟩)),
       lt_of_not_ge (fun a=>h (mem_iUnion.mpr ⟨j,Or.inr a⟩))⟩
    constructor
    · intro j
      have l0:l j-a≤X x j:=lo j
      change l j-b≤X x j
      rcases lt_abs.mp (t j).1 with h'|h' <;>linarith
    · intro j
      have h0:X x j≤u j+a:=hi j
      change X x j≤u j+b
      rcases lt_abs.mp (t j).2 with h'|h' <;>linarith
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl e₁))

def boxMass (μ:Measure Ω) (X:Ω→Vec k) (l u:Vec k) (d:ℝ):=
  μ.real (X ⁻¹' rangeBox l u d)

def blurred (μ:Measure Ω) (X:Ω→Vec k) (l u:Vec k) (v:ℝ≥0) (d:ℝ):=
  (μ.prod (jitterLaw k 1)).real (perturbed X v (rangeBox l u d))

theorem remove (μ:Measure Ω) [IsProbabilityMeasure μ] (X Y:Ω→Vec k) (l u:Vec k)
    {v:ℝ≥0} (vp:v≠0) {d e A:ℝ} (dn:0≤d)
    (bd:∀j:Fin k,∀q:ℝ,μ.real {x| |Y x j-q|≤2*d} ≤ e)
    (b₁:|blurred μ X l u v d-blurred μ Y l u v d|≤A)
    (b₂:|blurred μ X l u v (-d)-blurred μ Y l u v (-d)|≤A):
    |boxMass μ X l u 0 - boxMass μ Y l u 0| ≤ A + k*(2*e) + 2*noiseCost k v d:=by
  have inc (Z:Ω→Vec k) (r:ℝ):boxMass μ Z l u r≤blurred μ Z l u v (r+d)+noiseCost k v d ∧
      blurred μ Z l u v r≤boxMass μ Z l u (r+d)+noiseCost k v d:=box_sandwich μ Z l u vp dn r
  have down:= (inc X (-d)).2
  have up:=(inc X 0).1
  have F:=(inc Y d).2
  have G:=(inc Y (-(2*d))).1
  rw [neg_add_cancel] at down
  rw [zero_add] at up
  rw [show -(2*d)+d= -d by ring] at G
  have u₀:boxMass μ Y l u (d+d)≤boxMass μ Y l u 0 + k*(2*e):=
    move_faces μ Y l u bd _ _ (by linarith) (by linarith)
  have l₀:boxMass μ Y l u 0≤boxMass μ Y l u (-(2*d)) + k*(2*e):=
    move_faces μ Y l u bd _ _ (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith only [down,G,l₀,(abs_le.mp b₂).1],
    by linarith only [up,F,u₀,(abs_le.mp b₁).2]⟩

end OrdinaryWildThreeHalves.EvenFit.Motion
