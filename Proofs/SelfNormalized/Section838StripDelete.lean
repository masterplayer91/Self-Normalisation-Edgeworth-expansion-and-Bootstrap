import SelfNormalized.Section838StripBad
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 1250000
open Set
-- Theorem 4.1 deletion and independent-product lemmas,
-- OrdinaryWildThreeHalves.lean lines 1031--1073 and 6483--6565.
def partialSN {ι : Type*} (I : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ I, x i) / √(∑ i ∈ I, (x i)^2)

private theorem partial_facts {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    (partialSN I x)^2 ≤ (I.card : ℝ) ∧
    partialSN I x * √(∑ i ∈ I, (x i)^2) = ∑ i ∈ I, x i := by
  let Q := ∑ i ∈ I, (x i)^2
  have qn : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
  have cs : (∑ i ∈ I, x i)^2 ≤ (I.card : ℝ)*Q := by
    simpa [Q] using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) x
  change ((∑ i ∈ I, x i)/√Q)^2 ≤ _ ∧ ((∑ i ∈ I, x i)/√Q)*√Q = _
  by_cases h : Q=0
  · have z : (∑ i ∈ I, x i) = 0 := by rw [h,mul_zero] at cs; nlinarith [sq_nonneg (∑ i ∈ I, x i)]
    simp [h,z]
  · have qp : 0<Q := lt_of_le_of_ne qn (Ne.symm h)
    have r := Real.sq_sqrt qn
    constructor
    · rw [div_pow, r]
      exact (div_le_iff₀ qp).mpr cs
    · exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr qp).ne'

/-- Fixing a collection of designated rows costs at most its cardinality in
squared score. This holds even when either denominator vanishes. -/
theorem deleted_rows_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (x : ι → ℝ) :
    (partialSN univ x)^2 ≤ (I.card : ℝ) + (partialSN Iᶜ x)^2 := by
  let u := partialSN I x
  let v := partialSN Iᶜ x
  let A := √(∑ i ∈ I, (x i)^2)
  let B := √(∑ i ∈ Iᶜ, (x i)^2)
  have hsum : u*A+v*B = ∑ i, x i := by
    rw [(partial_facts I x).2,(partial_facts Iᶜ x).2, sum_add_sum_compl]
  have hsq : A^2+B^2 = ∑ i, (x i)^2 := by
    dsimp only [A,B]; rw [sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),sum_add_sum_compl]
  have nn : 0 ≤ A^2+B^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have C : (u*A+v*B)^2 ≤ (u^2+v^2)*(A^2+B^2) := by nlinarith [sq_nonneg (u*B-v*A)]
  have cap : u^2 ≤ (I.card:ℝ) := (partial_facts I x).1
  change ((∑ i, x i)/√(∑ i, (x i)^2))^2 ≤ (I.card:ℝ)+v^2
  rw [←hsum,←hsq,div_pow,sq_sqrt nn]
  rcases eq_or_lt_of_le nn with z|pos
  · rw [← z]; simp; positivity
  · exact (div_le_iff₀ pos).mpr (C.trans (mul_le_mul_of_nonneg_right (add_le_add_right cap _) nn))

def residualTail {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) {n:ℕ}
    (Y:α→ℝ) (I:Finset (Fin n)) (v:ℝ) : ℝ :=
  (Measure.pi fun _:{i:Fin n // i∉I} => (P:Measure α)).real
    {x | v≤(partialSN univ (fun i=>Y (x i)))^2}

theorem complement_score {α:Type*} {n:ℕ} (Y:α→ℝ) (I:Finset (Fin n)) (x:Fin n→α) :
    partialSN Iᶜ (fun i=>Y (x i)) =
      partialSN univ (fun i:{i:Fin n // i∉I}=>Y (x i)) := by
  have ss (f:Fin n→ℝ): (∑i∈Iᶜ,f i)=∑i:{i:Fin n // i∉I},f i:=by
    rw [Finset.sum_subtype];intro i;simp
  exact congrArg₂ (fun a b:ℝ=>a/sqrt b) (ss _) (ss _)

/-- Factorization of any complementary-row event against the product of
the designated row weights. The event may depend jointly on every remaining row. -/
theorem witness_event_integral {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {n:ℕ} (I:Finset (Fin n)) (f:Fin n→α→ℝ) (E:Set ({i:Fin n // i∉I}→α)) (em:MeasurableSet E) :
    (∫x,(∏i∈I,f i (x i))*(E.indicator (fun _=>1) (fun i=>x i.val)) ∂Base.sample P n)
      =(∏i∈I,∫y,f i y ∂(P:Measure α))*(Measure.pi fun _:{i:Fin n // i∉I}=>(P:Measure α)).real E := by
  let A:= {i:Fin n // i∈I}
  let C:= {i:Fin n // i∉I}
  let U:Measure (A→α):=Measure.pi fun _:{i:Fin n // i∈I}=>(P:Measure α)
  let V:Measure (C→α):=Measure.pi fun _:{i:Fin n // i∉I}=>(P:Measure α)
  let F:=fun y:A→α=>∏i:A,f i.val (y i)
  let G:=E.indicator (fun _=>(1:ℝ))
  let e:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:Fin n=>α) (fun i=>i∈I)
  have mp:MeasurePreserving e (Base.sample P n) (U.prod V):=by
    convert measurePreserving_piEquivPiSubtypeProd (fun _:Fin n=>(P:Measure α)) (fun i=>i∈I) using 1; congr 2
    dsimp only [U]; congr 1; exact Subsingleton.elim _ _
  have pt (x:Fin n→α) : (∏i∈I,f i (x i))*(E.indicator (fun _=>1) (fun i=>x i.val))=F (e x).1*G (e x).2:=by
    congr 1
    · change _=∏i:{i:Fin n // i∈I},f i (x i)
      exact prod_subtype I (by simp) _
  have eg: (∫y,G y ∂V)=V.real E:=by
    dsimp only [G];rw [integral_indicator em,setIntegral_const,smul_eq_mul,mul_one]
  have ef: (∫y,F y ∂U)=∏i∈I,∫z,f i z ∂(P:Measure α):=by
    let ms:∀_:A,MeasureSpace α:=fun _=>⟨(P:Measure α)⟩
    have h: (∫y,F y ∂U)=∏i:A,∫z,f i z ∂(P:Measure α):=
      @integral_fintype_prod_eq_prod ℝ _ A _ (fun _=>α) (fun i=>f i) ms
        (fun _=>inferInstanceAs (SigmaFinite (P:Measure α)))
    exact h.trans (prod_subtype I (by simp) (fun i=>∫z,f i z ∂(P:Measure α))).symm
  simp_rw [pt]
  rw [mp.integral_comp' (fun w=>F w.1*G w.2),integral_prod_mul,ef,eg]

/-- Exact independence between a product of witness weights on the designated
rows and a self-normalized exceedance on their complement. -/
theorem witness_complement_integral {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {n:ℕ} (Y:α→ℝ) (ym:Measurable Y) (I:Finset (Fin n)) (f:Fin n→α→ℝ) (v:ℝ) :
    (∫x,(∏i∈I,f i (x i))*(if v≤(partialSN Iᶜ (fun i=>Y (x i)))^2 then 1 else 0) ∂Base.sample P n)
      =(∏i∈I,∫y,f i y ∂(P:Measure α))*residualTail P Y I v := by
  let E:Set ({i:Fin n // i∉I}→α):={x|v≤(partialSN univ (fun i=>Y (x i)))^2}
  have em:MeasurableSet E:=by apply measurableSet_le measurable_const;unfold partialSN;fun_prop
  simp_rw [complement_score Y I]
  exact witness_event_integral P I f E em

/-- Removing the designated rows costs their number in squared score.
The remaining scalar probability multiplies the witness cost even when
the decision uses every row. -/
theorem joint_witness_exceedance {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {n:ℕ} (Y:α→ℝ) (ym:Measurable Y) (I:Finset (Fin n)) (f:Fin n→α→ℝ) (v:ℝ)
    {C:ℝ} (fm:∀i,Measurable (f i)) (fn:∀i x,0≤f i x) (cap:∀i x,f i x≤C) :
    (∫x,(∏i∈I,f i (x i))*(if v≤(partialSN univ (fun i=>Y (x i)))^2 then 1 else 0) ∂Base.sample P n)
      ≤ (∏i∈I,∫y,f i y ∂(P:Measure α))*residualTail P Y I (v-I.card) := by
  let F:=fun x:Fin n→α=>∏i∈I,f i (x i)
  have non(x):0≤F x:=prod_nonneg (fun i _=>fn i (x i))
  have ff:Measurable F:=Finset.measurable_prod _ (fun i _=>(fm i).comp (measurable_pi_apply i))
  have fi:Integrable F (Base.sample P n):=int_bdd _ ff (V:=∏_i∈I,C) (fun x=>by
    rw [abs_of_nonneg (non x)];exact prod_le_prod (fun i _=>fn i _) (fun i _=>cap i _))
  let E:=fun (A:Finset (Fin n)) b=>{x:Fin n→α|b≤(partialSN A (fun i=>Y (x i)))^2}
  have em(A b):MeasurableSet (E A b):=by apply measurableSet_le measurable_const;unfold partialSN;fun_prop
  have he : E univ v ⊆ E Iᶜ (v-I.card) := by
    intro x hx
    have q:=deleted_rows_sq I (fun i=>Y (x i))
    exact sub_le_iff_le_add'.mpr (hx.trans q)
  have eq(A b)(x): F x*(if b≤(partialSN A (fun i=>Y (x i)))^2 then 1 else 0)=(E A b).indicator F x:=by
    change F x*(if x∈E A b then 1 else 0)=(E A b).indicator F x
    by_cases h:x∈E A b <;> simp [Set.indicator,h]
  rw [←witness_complement_integral P Y ym I f (v-I.card)]
  change (∫x,F x*_ ∂Base.sample P n)≤∫x,F x*_ ∂Base.sample P n
  simp_rw [eq];apply integral_mono (fi.indicator (em _ _)) (fi.indicator (em _ _))
  intro x;by_cases h:x∈E univ v
  · rw [indicator_of_mem h,indicator_of_mem (he h)]
  · rw [indicator_of_not_mem h];exact indicator_nonneg (fun x _=>non x) _



#print axioms joint_witness_exceedance
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
