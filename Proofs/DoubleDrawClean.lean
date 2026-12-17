import DoubleDrawGaussian
import DoubleDrawMarks
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

attribute [local instance] drawInst

def noiseSize (n : ℕ) (t : ℝ) := 100 * t * sqrt n

structure Accurate (x : Fin n → ℝ) (t : ℝ) (r : Pick n) : Prop where
  linear : |∑ i, x (r i)| ≤ noiseSize n t
  quadratic : |(∑ i, x (r i)^2) - n| ≤ noiseSize n t

structure Clean (t : ℝ) (x : Fin n → ℝ) (f g : Pick n) : Prop where
  peak : ∀ i, |x i| ≤ 10*t
  orig : Accurate x t id
  first : Accurate x t f
  second : Accurate x t (f ∘ g)

lemma from_scores (hn : 0<n) (t : ℝ) (ht : 1 ≤ t) (x : Fin n → ℝ) (f g : Pick n)
    (h : ℝ → ℝ)
    (u : ¬ deviation (100*t^2) (fun i => scale n t*h (x i)) f g)
    (v : ¬ deviation (100*t^2) (fun i => scale n t*(-h (x i))) f g)
    (r : Pick n) (hr : r = id ∨ r = f ∨ r = f ∘ g) :
    |∑ i, h (x (r i))| ≤ noiseSize n t := by
  have up : (∑ i, scale n t*h (x (r i))) ≤ 100*t^2 := by
    unfold deviation at u
    simp only [not_or,not_lt] at u
    rcases hr with rfl|rfl|rfl
    · exact u.1
    · exact u.2.1
    · exact u.2.2
  have lo : (∑ i, scale n t*(-h (x (r i)))) ≤ 100*t^2 := by
    unfold deviation at v
    simp only [not_or,not_lt] at v
    rcases hr with rfl|rfl|rfl
    · exact v.1
    · exact v.2.1
    · exact v.2.2
  rw [← Finset.mul_sum] at up lo
  rw [Finset.sum_neg_distrib,mul_neg] at lo
  have hp : 0<t := by linarith
  have hs : 0 < scale n t := by unfold scale; positivity
  apply le_of_mul_le_mul_left _ hs
  rw [← abs_of_pos hs,←abs_mul,abs_of_pos hs]
  have eq : scale n t * noiseSize n t = 100*t^2 := by
    unfold scale noiseSize
    field_simp
    ring
  rw [eq]
  exact abs_le.mpr ⟨by linarith,up⟩

def noiseBad (n : ℕ) (t : ℝ) :=
  {w : Two (Fin n → ℝ) n | ¬Clean t w.1.1 w.1.2 w.2}

lemma column_tail (hn : 0<n) {t : ℝ} (ht : 1 ≤ t)
    (hs : scale n t*(1+(10*t)^2) ≤ 1/16) :
    (two (gaussianColumn n) n).real (noiseBad n t) ≤ (2*n+12)*cheap t := by
  let U := ((light t n)ᶜ ×ˢ (Set.univ : Set (Pick n))) ×ˢ (Set.univ : Set (Pick n))
  let V := badScore n id t
  let W := badScore n (fun x => -x) t
  let Y := badScore n (fun x => x^2-1) t
  let Z := badScore n (fun x => -(x^2-1)) t
  have sub : noiseBad n t ⊆ U ∪ V ∪ W ∪ Y ∪ Z := by
    rintro ⟨⟨x,f⟩,g⟩ hx
    by_contra hh
    simp only [mem_union,not_or] at hh
    obtain ⟨⟨⟨⟨hu,hv⟩,hw⟩,hy⟩,hz⟩ := hh
    have p : x ∈ light t n := by
      by_contra h
      exact hu ⟨⟨h,mem_univ _⟩,mem_univ _⟩
    have ok (r : Pick n) (hr : r=id ∨ r=f ∨ r=f ∘ g) : Accurate x t r := by
      constructor
      · exact from_scores hn t ht x f g id (fun a => hv ⟨p,a⟩) (fun a => hw ⟨p,a⟩) r hr
      · have a := from_scores hn t ht x f g (fun y => y^2-1) (fun a => hy ⟨p,a⟩)
          (fun a => hz ⟨p,a⟩) r hr
        simpa [Finset.sum_sub_distrib] using a
    exact hx ⟨p,ok id (Or.inl rfl),ok f (Or.inr (Or.inl rfl)),ok _ (Or.inr (Or.inr rfl))⟩
  let μ := two (gaussianColumn n) n
  have hU : μ.real U ≤ (n:ℝ)*(2*cheap t) := by
    simp only [μ,two,U,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    exact light_tail t (by linarith)
  apply (measureReal_mono sub).trans
  have hV : μ.real V ≤ _ := score_tail hn linear_score ht hs
  have hW : μ.real W ≤ _ := score_tail hn linear_score.neg ht hs
  have hY : μ.real Y ≤ _ := score_tail hn quadratic_score ht hs
  have hZ : μ.real Z ≤ _ := score_tail hn quadratic_score.neg ht hs
  linarith only [hU,hV,hW,hY,hZ,measureReal_union_le (μ:=μ) U V,
    measureReal_union_le (μ:=μ) (U ∪ V) W,measureReal_union_le (μ:=μ) (U ∪ V ∪ W) Y,
    measureReal_union_le (μ:=μ) (U ∪ V ∪ W ∪ Y) Z]

def allNoise (n : ℕ) (t : ℝ) :=
  {w : Two (recordSpace n) n | ∀ j, Clean t (w.1.1.2 j) w.1.2 w.2}

lemma noise_tail (hn : 0<n) (h0 : 0 ≤ RareColumns.cellRate n)
    (h1 : RareColumns.cellRate n ≤ 1) {t : ℝ} (ht : 1 ≤ t)
    (hs : scale n t*(1+(10*t)^2) ≤ 1/16) :
    (joint2 n).real (allNoise n t)ᶜ ≤ (size n:ℝ)*((2*n+12)*cheap t) := by
  letI := RareColumns.markLaw_probability h0 h1
  letI := sample_prob (p:=size n) h0 h1
  letI : IsProbabilityMeasure (RareColumns.array (RareColumns.cellRate n) n (size n)) := ⟨by
    simp only [RareColumns.array,RareColumns.col,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  letI : IsProbabilityMeasure (gauss n (size n)) := ⟨by
    simp only [gauss,gaussianColumn,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  have mp : MeasurePreserving Prod.snd (original n) (gauss n (size n)) :=
    ⟨measurable_snd,by simp [original,sampleLaw]⟩
  let B (j : Fin (size n)) := {w : Two (recordSpace n) n | ¬Clean t (w.1.1.2 j) w.1.2 w.2}
  have bd (j : Fin (size n)) : (joint2 n).real (B j) ≤ (2*n+12)*cheap t := by
    have h := (projection (gaussianColumn n) j).comp mp
    have e := MeasurePreserving.id (resamplingLaw n)
    exact (pull_real ((h.prod e).prod e) (noiseBad n t)).trans (column_tail hn ht hs)
  have sub : (allNoise n t)ᶜ ⊆ ⋃ j, B j := by
    intro x hx
    exact mem_iUnion.mpr (not_forall.mp hx)
  refine (measureReal_mono sub).trans ?_
  simpa only [Fintype.card_fin] using union_price B bd
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.noise_tail
