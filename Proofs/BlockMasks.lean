import BlockNodes
/-! A common probability space for every subset of the switched rows. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

open ProbabilityTheory RowCoefficient

theorem mask_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ℕ → ℝ) :
    ∑ T ∈ S.powerset, (-1:ℝ)^(S.card-T.card) * a T.card = fd a S.card 0 := by
  induction S using Finset.induction_on generalizing a with
  | empty => simp [fd]
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi,sum_powerset_insert hi,fd_step,← ih,← sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    have sub := mem_powerset.mp ht
    have hT : i ∉ T := fun h => hi (sub h)
    have le := card_le_card sub
    rw [card_insert_of_not_mem hT,show S.card+1-T.card = S.card-T.card+1 by omega,
      show S.card+1-(T.card+1) = S.card-T.card by omega,pow_succ]
    ring

def full {ι : Type} [Fintype ι] (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (n j : ℕ) (x : ι → Vec p) :=
  gaussianBoundary A B (Sum.elim
    (fun l => (∑ i, x i l) / √((n-j:ℕ):ℝ))
    (fun l => (∑ i, (x i l)^2) / ((n-j:ℕ):ℝ)))

theorem full_meas {ι : Type} [Fintype ι] (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Set (Vec p)} (hb : MeasurableSet B) (n j : ℕ) :
    Measurable (full (ι:=ι) A B n j) := by
  let F := fun z : (ι → Vec p) × Vec p => fun l =>
    ((∑ k,A l k * z.2 k)+(∑ i,z.1 i l) / √((n-j:ℕ):ℝ)) /
      √(1+(∑ i,(z.1 i l)^2)/((n-j:ℕ):ℝ))
  have mf : Measurable F := by unfold F; fun_prop
  exact (measurable_measure_prodMk_left (ν:=Measure.pi (fun _ : Fin p => gaussianReal 0 1))
    (mf hb)).ennreal_toReal

def selected (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (n : ℕ) (S : Finset (Fin r)) (x : Rows r p) :=
  full A B n S.card (fun i : S => x i)

theorem selected_meas (A : Matrix (Fin p) (Fin p) ℝ) {B : Set (Vec p)}
    (hb : MeasurableSet B) (n : ℕ) (S : Finset (Fin r)) : Measurable (selected A B n S) :=
  (full_meas A hb n S.card).comp
    (show Measurable (fun x : Rows r p => fun i : S => x i) by fun_prop)

theorem project (P : RowLaw p) (S : Finset (Fin r)) :
    MeasurePreserving (fun x : Rows r p => fun i : S => x i)
      (rawSample P r) (Measure.pi fun _ : S => (P : Measure (Vec p))) := by
  let μ := (P : Measure (Vec p))
  letI : IsProbabilityMeasure μ := P.2
  letI : IsProbabilityMeasure (Measure.pi fun _ : {i : Fin r // ¬ i ∈ S} => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin r => μ) (fun i => i ∈ S)
  have e : Subtype.fintype (fun i : Fin r => i ∈ S) = Finset.Subtype.fintype S :=
    Subsingleton.elim _ _
  rw [e] at h
  have fst : MeasurePreserving Prod.fst ((Measure.pi fun _ : S => μ).prod
      (Measure.pi fun _ : {i : Fin r // ¬ i ∈ S} => μ)) (Measure.pi fun _ : S => μ) :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact fst.comp h

theorem selected_eval (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Set (Vec p)} (hb : MeasurableSet B) (n : ℕ) (S : Finset (Fin r)) :
    (∫ x, selected A B n S x ∂rawSample P r) =
      ∫ x, full A B n S.card x ∂rawSample P S.card := by
  let μ := (P : Measure (Vec p))
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : S => Vec p) e
  have mp := measurePreserving_piCongrLeft (fun _ : S => μ) e
  have eq (x : Rows S.card p) : full A B n S.card (E x) = full A B n S.card x := by
    have he (i : Fin S.card) : E x (e i) = x i := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : S => Vec p) e x i
    unfold full
    apply congrArg (gaussianBoundary A B)
    funext l
    cases l with
    | inl l =>
      simp only [Sum.elim_inl,← e.sum_comp (fun i => E x i l),he]
    | inr l =>
      simp only [Sum.elim_inr,← e.sum_comp (fun i => (E x i l)^2),he]
  have pr := project P S
  calc
    _ = ∫ x : S → Vec p, full A B n S.card x ∂(Measure.pi fun _ : S => μ) := by
      rw [← pr.map_eq,integral_map pr.measurable.aemeasurable (full_meas A hb _ _).aestronglyMeasurable]
      rfl
    _ = ∫ x, full A B n S.card (E x) ∂rawSample P S.card :=
      (mp.integral_comp E.measurableEmbedding _).symm
    _ = _ := by simp_rw [eq]

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.selected_eval
