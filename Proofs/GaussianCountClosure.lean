import GaussianHolderPositive

noncomputable section
namespace SelfNormalized.GaussianCountClosure
open Filter Finset MeasureTheory ProbabilityTheory Real RectangleSieve ProjectionSummation
open Specification Experiments PopulationAssembly ScalarEdgeworth GaussianHolderHeat
open scoped BigOperators Topology

private theorem corrMeas {p} (A : Matrix (Fin p) (Fin p) ℝ) : Measurable (correlatedObservation A) := by
  unfold correlatedObservation;fun_prop

private theorem marginal {p} (A : Matrix (Fin p) (Fin p) ℝ) (diag : ∀j,(A*A.transpose) j j=1) (j:Fin p) :
    (standardArray p).map (fun g=>correlatedObservation A g j)=gaussianReal 0 1 := by
  have m := ProjectedSandwich.factorLaw_marginal A diag j
  rw [ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j) (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at m
  exact m

/-- The Gaussian singleton exit mass in the actual correlated vector. -/
theorem marginal_exit {p} (A : Matrix (Fin p) (Fin p) ℝ) (diag : ∀j,(A*A.transpose) j j=1)
    (a b : Vec p) (ord : ∀j,a j≤b j) (j : Fin p) :
    intersection (gaussianWeight A (fun i => Set.Ioc (a i) (b i))) {j} = 1-(gaussianCdf (b j)-gaussianCdf (a j)) := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have mB := fun T=>(measurable_pattern (fun i=>Set.Ioc (a i) (b i)) (fun _=>measurableSet_Ioc) T).preimage (corrMeas A)
  rw [gaussianWeight,atoms_intersection _ _ mB]
  have h : {g | {j}⊆violations (fun i=>Set.Ioc (a i) (b i)) (correlatedObservation A g)}
       = (fun g=>correlatedObservation A g j) ⁻¹' (Set.Ioc (a j) (b j))ᶜ := by ext g;simp [violations,exitPattern]
  have cm : Measurable (fun g=>correlatedObservation A g j) := (measurable_pi_apply j).comp (corrMeas A)
  rw [h,←map_measureReal_apply cm measurableSet_Ioc.compl,
      marginal A diag,measureReal_compl measurableSet_Ioc,measureReal_univ_eq_one]
  have e : Set.Ioc (a j) (b j)=Set.Iic (b j)\Set.Iic (a j) := by ext x;simp [and_comm]
  rw [e,measureReal_diff (Set.Iic_subset_Iic.mpr (ord j)) measurableSet_Iic];rfl

/-- Gaussian probability generating inequality for every *positive* weight w,
including arbitrarily small w. Letting w ↓ 0 produces the zero-count bound. -/
theorem positive_weight {p : ℕ} (P : RowLaw (p+1)) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (sp : spectralBounds P κ K)
    (fac : ∀i j,(∑ l,A i l*A j l)=correl P i j) (a b : Vec (p+1)) (ord : ∀j,a j≤b j)
    (w : ℝ) (hw : 0<w) :
    let G := gaussianWeight A (fun i => Set.Ioc (a i) (b i))
    countMoment G (w-1) ≤ ∏j,(1+(w^K-1)*intersection G {j})^(K⁻¹) := by
  classical
  let I := fun j=>Set.Ioc (a j) (b j)
  let G := gaussianWeight A I
  let N := fun g=>violations I (correlatedObservation A g)
  letI : IsProbabilityMeasure (standardArray (p+1)) := Measure.pi.instIsProbabilityMeasure _
  let d : BinaryIntervals (p+1) := ⟨A,K,fun _=>w^K,fun _=>1-w^K,a,b,hK,ord,
      fun _=>Real.rpow_pos_of_pos hw K,fun _=>by dsimp;linarith⟩
  have est := d.positive_binary_holder P row sp fac
  have diag (i) : (A*A.transpose) i i=1 := by simpa [Matrix.mul_apply] using (fac i i).trans (row i).2
  have hR (j) : (w^K+(1-w^K)*(gaussianCdf (b j)-gaussianCdf (a j))) = 1+(w^K-1)*intersection G {j} := by
    rw [show intersection G {j} = _ from marginal_exit A diag a b ord j];ring
  have htest (g : Vec (p+1)) (j:Fin (p+1)) :
    (intervalValue (w^K) (1-w^K) (a j) (b j) (correlatedObservation A g j))^(K⁻¹) =
      if j∈N g then w else 1 := by
    have hit : j∈N g ↔ ¬(a j<correlatedObservation A g j ∧ correlatedObservation A g j≤b j) := by simp only [N,I,violations,exitPattern,mem_filter,mem_univ,true_and,Set.mem_compl_iff,Set.mem_Ioc]
    by_cases h : a j<correlatedObservation A g j ∧ correlatedObservation A g j≤b j
    · simp [intervalValue,h,hit]
    · have rn : (w^K)^(K⁻¹)=w := by rw [←Real.rpow_mul hw.le,mul_inv_cancel₀ hK.ne',Real.rpow_one]
      rw [if_pos (hit.mpr h)]; simp only [intervalValue,h,ite_false,rn]
  have key (g : Vec (p+1)) : (∏j,(intervalValue (w^K) (1-w^K) (a j) (b j) (correlatedObservation A g j))^(K⁻¹))=w^(N g).card := by
    simp_rw [htest];simp [Finset.prod_ite_mem]
  have bMeas (T) := (measurable_pattern I (fun _=>measurableSet_Ioc) T).preimage (corrMeas A)
  have ii := countMoment_integral (standardArray (p+1)) N bMeas (w-1)
  change countMoment G (w-1) ≤ _
  dsimp only [d] at est
  simp_rw [key,hR] at est
  simpa [G,gaussianWeight,N] using (ii.trans_le (by simpa using est))

/-- The full CountHolder input to the population sieve for genuine, correlated
Gaussian projections of bounded half-open intervals. The only class assumptions
here are standardization, the spectral upper bound and the covariance factor. -/
theorem countHolder_Ioc {p : ℕ} (P : RowLaw (p+1)) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (sp : spectralBounds P κ K)
    (fac : ∀i j,(∑ l,A i l*A j l)=correl P i j) (a b : Vec (p+1)) (ord : ∀j,a j≤b j) :
    let G:=gaussianWeight A (fun i=>Set.Ioc (a i) (b i))
    CountHolder G (fun j=>intersection G {j}) K := by
  classical
  let G:=gaussianWeight A (fun i=>Set.Ioc (a i) (b i))
  have h (w : ℝ) (hw : 0<w) := positive_weight P A hK row sp fac a b ord w hw
  have val0 : countMoment G (-1)=G ∅ := by
    unfold countMoment
    simp [zero_pow_eq,Finset.card_eq_zero]
  constructor
  · have L : Continuous (fun w:ℝ=>countMoment G (w-1)) := by unfold countMoment; fun_prop
    have R : Continuous (fun w:ℝ=>∏j,(1+(w^K-1)*intersection G {j})^(K⁻¹)) := by
      apply continuous_finset_prod;intro j _
      exact ((continuous_const.add (((Real.continuous_rpow_const hK.le).sub continuous_const).mul continuous_const)).rpow_const (fun _=>Or.inr (inv_nonneg.mpr hK.le)))
    have zw : ∀ᶠ w:ℝ in 𝓝[>]0,countMoment G (w-1) ≤ ∏j,(1+(w^K-1)*intersection G {j})^(K⁻¹) :=
      mem_of_superset self_mem_nhdsWithin (fun w (hw : 0<w)=>h w hw)
    have z := le_of_tendsto_of_tendsto ((L.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
       ((R.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))) zw
    simpa [val0,Real.zero_rpow hK.ne',sub_eq_add_neg] using z
  · intro z hz; simpa using h (1+z) (by linarith)

end SelfNormalized.GaussianCountClosure
