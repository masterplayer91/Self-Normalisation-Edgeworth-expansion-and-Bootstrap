import DoubleDrawMeasure
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

attribute [local instance] drawInst
open RareColumns

def unitMark (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else 0
def copies (S : Finset (Fin n)) (r : Pick n) := ∑ i, unitMark S (r i)
def charge (S : Finset (Fin n)) (i : Fin n) := (1/16:ℝ)*unitMark S i
lemma copies_id (S : Finset (Fin n)) : copies S id = S.card := by
  simp [copies,unitMark,Finset.sum_boole]

lemma mark_price (S : Finset (Fin n)) :
    ∏ i, cost (charge S i) ≤ exp (S.card:ℝ) := by
  rw [← copies_id]
  unfold copies
  rw [exp_sum]
  apply Finset.prod_le_prod (fun _ _ => cost_nn _)
  intro i _
  refine le_trans ?_ (add_one_le_exp _)
  unfold charge cost unitMark
  simp only [id_eq]
  split_ifs <;> norm_num

abbrev joint2 (n : ℕ) := two (original n) n
def many (n : ℕ) : Set (Two (recordSpace n) n) :=
  {w | ((marked w.1.1).card:ℝ) ≤ 2*width n ∧
    deviation (12*width n) (charge (marked w.1.1)) w.1.2 w.2}

theorem many_prob (hn : 0<n) [IsProbabilityMeasure (original n)] :
    (joint2 n).real (many n) ≤ 3 * exp (-10*width n) := by
  let a := {z : recordSpace n | ((marked z).card:ℝ) ≤ 2*width n}
  let u := fun z : recordSpace n => charge (marked z)
  let marks := fun m : Marks n (size n) => Finset.univ.filter
    (fun i => ∃ j, m j i ≠ 0)
  have ma : MeasurableSet a := measurable_fst
    (Set.toFinite {m : Marks n (size n) | ((marks m).card:ℝ) ≤ 2*width n}).measurableSet
  have mu : Measurable u :=
    (measurable_of_finite (fun m => charge (marks m))).comp measurable_fst
  have h (x : recordSpace n) (_ : x ∈ a) (i : Fin n) : |u x i| ≤ 1/16 := by
    unfold u charge unitMark
    split <;> norm_num [abs_of_nonneg (show (0:ℝ) ≤ 1/16 by norm_num)]
  refine (deviation_measure hn _ a ma u mu (12*width n) h (fun _ => exp (2*width n))
    (integrable_const _) (fun _ => (exp_pos _).le)
    (fun x hx => (mark_price _).trans (exp_le_exp.mpr hx))).trans ?_
  simp only [integral_const,measureReal_univ_eq_one,one_smul,mul_assoc,←exp_add]
  exact le_of_eq (by ring_nf)

lemma count_ok (S : Finset (Fin n)) (f g : Pick n) (t : ℝ)
    (h : ¬ deviation (12*t) (charge S) f g) :
    copies S f ≤ 192*t ∧ copies S (f ∘ g) ≤ 192*t := by
  unfold deviation charge at h
  simp only [not_or,not_lt,←Finset.mul_sum] at h
  unfold copies
  simp only [Function.comp_apply]
  constructor <;> linarith [h.2.1,h.2.2]

def single (m : Marks n p) : Prop :=
  ∀ j i k, m j i ≠ 0 → m j k ≠ 0 → k = i

lemma pair_mark {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i k : Fin n) :
    (col q n).real {x | k ≠ i ∧ x i ≠ 0 ∧ x k ≠ 0} ≤ q^2 := by
  letI := markLaw_probability h0 h1
  by_cases eq : k=i
  · simp [eq,sq_nonneg]
  let D : Set Cell := {x | x ≠ 0}
  have hm : (markLaw q).real D = q := by
    have hz : (markLaw q).real {0} = 1-q := by
      simp [markLaw,measureReal_def,Measure.dirac_apply',Set.indicator,ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
    change (markLaw q).real ({0} : Set Cell)ᶜ = q
    rw [measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one,hz]
    ring
  let S := fun j : Fin n => if j=i ∨ j=k then D else univ
  have sub : {x : Fin n → Cell | k ≠ i ∧ x i ≠ 0 ∧ x k ≠ 0} ⊆ univ.pi S := by
    intro x hx
    apply mem_univ_pi.mpr
    intro j
    unfold S
    split_ifs with h
    · rcases h with rfl|rfl
      · exact hx.2.1
      · exact hx.2.2
    · exact mem_univ _
  refine (measureReal_mono sub).trans ?_
  rw [col,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,
    ←Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ←Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨eq,Finset.mem_univ k⟩)]
  have hprod : (∏ j ∈ (Finset.univ.erase i).erase k, ((markLaw q) (S j)).toReal) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hk := (Finset.mem_erase.mp hj).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [S,hk,hi]
  rw [hprod,one_mul,show S i = D by simp [S],show S k = D by simp [S]]
  change (markLaw q).real D * (markLaw q).real D ≤ _
  rw [hm,sq]

lemma col_collision {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (col q n).real {x | ∃ i k : Fin n, k ≠ i ∧ x i ≠ 0 ∧ x k ≠ 0} ≤ n*(n*q^2) := by
  simp only [setOf_exists]
  refine le_trans (union_price _ (d:=(n:ℝ)*q^2) ?_) (by simp)
  intro i
  simpa only [Fintype.card_fin] using union_price
    (fun k : Fin n => {x : Fin n → Cell | k ≠ i ∧ x i ≠ 0 ∧ x k ≠ 0}) (pair_mark h0 h1 i)

def collisionPrice (n : ℕ) := (size n:ℝ)*(n*(n*cellRate n^2))

theorem collision_prob (h0 : 0 ≤ cellRate n) (h1 : cellRate n ≤ 1) :
    (original n).real {z | ¬ single z.1} ≤ collisionPrice n := by
  letI := markLaw_probability h0 h1
  letI := sample_prob (p:=size n) h0 h1
  letI : IsProbabilityMeasure (gauss n (size n)) := ⟨by
    simp only [gauss,gaussianColumn,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  let A := {x : Fin n → Cell | ∃ i k, k ≠ i ∧ x i ≠ 0 ∧ x k ≠ 0}
  let B := fun j : Fin (size n) => {z : recordSpace n | z.1 j ∈ A}
  have sub : {z : recordSpace n | ¬ single z.1} ⊆ ⋃ j, B j := by
    intro z hz
    change ¬ single z.1 at hz
    unfold single at hz
    push_neg at hz
    obtain ⟨j,i,k,hi,hk,hki⟩ := hz
    exact mem_iUnion.mpr ⟨j,i,k,hki,hi,hk⟩
  have mp : MeasurePreserving Prod.fst (original n)
      (array (cellRate n) n (size n)) := ⟨measurable_fst,by simp [original,sampleLaw]⟩
  refine (measureReal_mono sub).trans ?_
  have H (j : Fin (size n)) : (original n).real (B j) ≤ (n:ℝ)*(n*cellRate n^2) :=
    (pull_real ((projection (col (cellRate n) n) j).comp mp) A).trans (col_collision h0 h1)
  simpa only [collisionPrice,Fintype.card_fin] using union_price B H
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.many_prob
#print axioms SelfNormalized.PrepivotFailure.collision_prob
