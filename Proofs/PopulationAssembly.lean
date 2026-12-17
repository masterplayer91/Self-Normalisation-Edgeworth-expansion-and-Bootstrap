import CdpCount

noncomputable section
namespace SelfNormalized.PopulationAssembly
open Finset MeasureTheory ProbabilityTheory Real Specification Experiments
open RectangleSieve ProjectionSummation
open scoped BigOperators

/-- The coordinate intervals are permitted to have open or closed endpoints. -/
def box {p : ℕ} (I : Fin p → Set ℝ) : Set (Vec p) := {x | ∀ j, x j ∈ I j}
def violations {p : ℕ} (I : Fin p → Set ℝ) (x : Vec p) := exitPattern (fun j => (I j)ᶜ) x

theorem zero_violations {p} (I : Fin p → Set ℝ) : violations I ⁻¹' {∅} = box I := by
  classical
  ext x
  simp [violations,exitPattern,box,Finset.filter_eq_empty_iff]

theorem measurable_pattern {p} (I : Fin p → Set ℝ) (hI : ∀ j, MeasurableSet (I j))
    (T : Finset (Fin p)) : MeasurableSet (violations I ⁻¹' {T}) := by
  unfold violations
  rw [exitPattern_preimage]
  refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
  split <;> simp [hI,(hI i).compl]

/-- `cap=0` gives the tangent surrogate for s=2. For s≥3 the paper takes
`cap v = χ(v/b)*(sqrt(1+v)-1-v/2)`. The common scale is applied to both ends. -/
def modifiedStatistic {n p : ℕ} (τ : ℝ) (cap : ℝ → ℝ) (x : Rows n p) : Vec p := fun j =>
  let U := fun i => OperatorCylinder.cutVec τ (x i) j
  let V := (∑ i, ((U i)^2-1))/(n:ℝ)
  ((∑ i, U i)/Real.sqrt n)/(1+V/2+cap V)

def correlatedObservation {p} (A : Matrix (Fin p) (Fin p) ℝ) (g : Vec p) : Vec p :=
  fun j => ∑ l, A j l*g l

def rowArray (n : ℕ) {p} (P : RowLaw p) : Measure (Rows n p) :=
  Measure.pi (fun _ : Fin n => (P : Measure (Vec p)))
def standardArray (p : ℕ) : Measure (Vec p) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
def sampleWeight {n p : ℕ} (P : RowLaw p) (τ : ℝ) (cap : ℝ → ℝ) (I : Fin p → Set ℝ) :=
  atoms (rowArray n P) (fun x => violations I (modifiedStatistic τ cap x))
def gaussianWeight {p} (A : Matrix (Fin p) (Fin p) ℝ) (I : Fin p → Set ℝ) :=
  atoms (standardArray p) (fun g => violations I (correlatedObservation A g))
def signedWeight {p} (U V : Measure (Vec p)) (I : Fin p → Set ℝ) : Weights p :=
  fun T => atoms U (violations I) T-atoms V (violations I) T

private theorem measurable_modified {p n} (τ : ℝ) {cap : ℝ → ℝ} (hc : Measurable cap) :
    Measurable (modifiedStatistic (n:=n) (p:=p) τ cap) := by
  have cut : Measurable (EndpointVariance.truncate τ) := by
    unfold EndpointVariance.truncate
    exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const
  apply measurable_pi_lambda; intro j
  have h (i : Fin n) : Measurable (fun x : Rows n p => OperatorCylinder.cutVec τ (x i) j) :=
    cut.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  dsimp [modifiedStatistic]
  fun_prop

private theorem measurable_corr {p} (A : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (correlatedObservation A) := by
  unfold correlatedObservation
  fun_prop

private theorem sample_int {n p} (P : RowLaw p) (τ : ℝ) (cap : ℝ → ℝ) (hcap : Measurable cap)
    (I : Fin p → Set ℝ) (hI : ∀ j, MeasurableSet (I j)) (J : Finset (Fin p)) :
    intersection (sampleWeight (n:=n) P τ cap I) J =
      (rowArray n P).real {x | J ⊆ violations I (modifiedStatistic τ cap x)} := by
  letI : IsProbabilityMeasure (P:Measure (Vec p)) := P.2
  letI : IsProbabilityMeasure (rowArray n P) := Measure.pi.instIsProbabilityMeasure _
  exact atoms_intersection _ _ (fun T => (measurable_pattern I hI T).preimage (measurable_modified τ hcap)) J

private theorem gaussian_int {p} (A : Matrix (Fin p) (Fin p) ℝ) (I : Fin p → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (J : Finset (Fin p)) :
    intersection (gaussianWeight A I) J =
      (standardArray p).real {g | J ⊆ violations I (correlatedObservation A g)} := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  exact atoms_intersection _ _ (fun T => (measurable_pattern I hI T).preimage (measurable_corr A)) J

private theorem signed_int {p} (U V : Measure (Vec p)) [IsFiniteMeasure U] [IsFiniteMeasure V]
    (I : Fin p → Set ℝ) (hI : ∀ j, MeasurableSet (I j)) (J : Finset (Fin p)) :
    intersection (signedWeight U V I) J =
      U.real {x | J ⊆ violations I x}-V.real {x | J ⊆ violations I x} := by
  rw [←atoms_intersection U _ (measurable_pattern I hI) J, ←atoms_intersection V _ (measurable_pattern I hI) J]
  unfold intersection signedWeight
  rw [←sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem gaussian_zero {p} (A : Matrix (Fin p) (Fin p) ℝ) (I : Fin p → Set ℝ) :
    gaussianWeight A I ∅ = gaussianBoundary A (box I) 0 := by
  unfold gaussianWeight atoms standardArray gaussianBoundary
  congr 2
  ext g
  change (correlatedObservation A g ∈ violations I ⁻¹' {∅}) ↔ _
  rw [zero_violations]
  simp [correlatedObservation]
  rfl

/-- D at both arbitrary and vanishing skewness. -/
def logCut (r : ℝ) := 1 + max 0 (Real.log r⁻¹)

/-- The physical input at a retained rectangle. `U,V` represent one consistent
intermediate signed polynomial. `b` is the large-observation scale, `a` is the
omitted skewness scale. Nothing in the record postulates the final comparison
between the population statistic and its Edgeworth expansion. -/
structure RetainedInputs {n p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (I : Fin p → Set ℝ) (s : ℕ) (U V : Measure (Vec p))
    (τ : ℝ) (cap : ℝ→ℝ) (b a q B C K c m Cdel Ccoef : ℝ) : Prop where
  normalize : U.real Set.univ - V.real Set.univ = 1
  retained : Real.exp (-(4*logCut (b+a))) ≤ gaussianBoundary A (box I) 0
  gaussianHolder : CountHolder (gaussianWeight A I) (fun j => intersection (gaussianWeight A I) {j}) K
  deletion : |rectangleMass P n (box I) - (rowArray n P).real {x | modifiedStatistic τ cap x ∈ box I}| ≤
    Cdel*(b*(logCut (b+a))^(q+1) + (b+a)^2)
  projected : ∀ i, 1 ≤ i → i ≤ min (sieveCutoff (logCut (b+a)) B C K 2) p →
    ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
    |(rowArray n P).real {x | J ⊆ violations I (modifiedStatistic τ cap x)} -
     (U.real {x | J ⊆ violations I x} - V.real {x | J ⊆ violations I x})| ≤
       Real.exp (-((momentExponent K c+2)*logCut (b+a))) *
       (c^i*(standardArray p).real {g | J ⊆ violations I (correlatedObservation A g)})
  signedEnvelope : ∀ i ∈ Ico (sieveCutoff (logCut (b+a)) B C K 2) (p+1),
    ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
    |U.real {x | J ⊆ violations I x} - V.real {x | J ⊆ violations I x}| ≤
      Real.exp (C*m*Real.log (Real.exp 1*m*logCut (b+a))+C*m*Real.log (1+(i:ℝ))) *
        (standardArray p).real {g | J ⊆ violations I (correlatedObservation A g)}
  coefficients : |(U.real (box I)-V.real (box I)) - expansion P A (box I) s n| ≤
    Ccoef*(b*(logCut (b+a))^q+a)

/-- All sieve and rate algebra for the *actual* retained population rectangle.
For the general theorem insert b = tailScale n p q, a = (wScale n p)^s.
For the zero joint skewness two-term case use a = 0. -/
theorem retained_population {n p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (I : Fin p → Set ℝ) (hI : ∀ j, MeasurableSet (I j)) (s : ℕ)
    (U V : Measure (Vec p)) [IsFiniteMeasure U] [IsFiniteMeasure V]
    (τ : ℝ) (cap : ℝ→ℝ) (hcap : Measurable cap) (b a q B C K c m Cdel Ccoef : ℝ)
    (hb : 0≤b) (ha : 0≤a) (hq : 0≤q) (hr : 0 < b+a) (small : b+a≤1)
    (hC : 0≤C) (hK : 0<K) (hc : 0≤c) (hd : 0≤Cdel) (he : 0≤Ccoef)
    (hD : 1 ≤ Real.log (logCut (b+a))) (hm : 0<m) (hmD : m ≤ logCut (b+a))
    (hmB : m*Real.log (logCut (b+a))≤B*logCut (b+a)) (hCm : C*m≤logCut (b+a)/2)
    (est : RetainedInputs (n:=n) P A I s U V τ cap b a q B C K c m Cdel Ccoef) :
    |rectangleMass P n (box I)-expansion P A (box I) s n| ≤
       (2*Cdel+2+Ccoef)*(a+b*(logCut (b+a))^(q+1)) := by
  classical
  let D := logCut (b+a)
  let W := sampleWeight (n:=n) P τ cap I
  let S := signedWeight U V I
  let G := gaussianWeight A I
  letI : IsProbabilityMeasure (P:Measure (Vec p)) := P.2
  letI : IsProbabilityMeasure (rowArray n P) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have D1 : 1≤D := by dsimp [D,logCut]; linarith [le_max_left 0 (Real.log (b+a)⁻¹)]
  have Dpos : 0<D := zero_lt_one.trans_le D1
  have mass : intersection W ∅=intersection S ∅ := by
    simp only [W,S,sample_int _ _ _ hcap _ hI,signed_int _ _ _ hI,empty_subset, Set.setOf_true,measureReal_univ_eq_one,est.normalize]
  have probs (j) : 0 ≤ intersection G {j} ∧ intersection G {j}≤1 := by
    rw [show intersection G {j} = _ from gaussian_int A I hI {j}]
    exact ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩
  have suff := aggregate_raw (D:=D) (B:=B) (C:=C) (K:=K) (c:=c) (X:=2) (m:=m)
    W S G (fun j => intersection G {j}) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    mass Dpos hD hC hK probs hc hm hmD hmB hCm
    (by rw [show G ∅ = _ from gaussian_zero A I]; exact est.retained) est.gaussianHolder
    (by simpa only [S,G,D,signed_int _ _ _ hI,gaussian_int _ _ hI] using est.signedEnvelope)
    (by simpa only [W,S,G,D,sample_int _ _ _ hcap _ hI,signed_int _ _ _ hI,gaussian_int _ _ hI] using est.projected)
  have emptyW : W ∅=(rowArray n P).real {x | modifiedStatistic τ cap x ∈ box I} := by
    unfold W sampleWeight atoms
    congr 1; ext x
    change (modifiedStatistic τ cap x ∈ violations I ⁻¹' {∅}) ↔ _
    rw [zero_violations]; rfl
  have emptyS : S ∅=U.real (box I)-V.real (box I) := by simp [S,signedWeight,atoms,zero_violations]
  have exp1 : Real.exp (-D) ≤ b+a := by
    rw [←Real.exp_log hr]
    apply Real.exp_le_exp.mpr
    dsimp [D,logCut]; rw [Real.log_inv]
    linarith [le_max_right 0 (-Real.log (b+a))]
  have small2 : (b+a)^2≤b+a := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr small)]
  have exp2 : Real.exp (-(2*D))≤(b+a)^2 := by
    rw [show -(2*D)=(-D)+(-D) by ring, Real.exp_add,pow_two]
    exact mul_self_le_mul_self (Real.exp_pos _).le exp1
  have basele : b+a≤a+b*D^(q+1) := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_rpow D1 (by linarith : 0≤q+1)) hb
    linarith
  have degreele := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le D1 (by linarith : q≤q+1)) hb
  rw [emptyW,emptyS] at suff
  have triangle := abs_sub_le (rectangleMass P n (box I)) ((rowArray n P).real {x | modifiedStatistic τ cap x ∈ box I}) (expansion P A (box I) s n)
  have triangle2 := abs_sub_le ((rowArray n P).real {x | modifiedStatistic τ cap x ∈ box I}) (U.real (box I)-V.real (box I)) (expansion P A (box I) s n)
  have del := est.deletion; have coeff := est.coefficients
  change _ ≤ Cdel*(b*D^(q+1)+(b+a)^2) at del
  change _ ≤ Ccoef*(b*D^q+a) at coeff
  have delb : Cdel*(b*D^(q+1)+(b+a)^2) ≤ Cdel*(2*(a+b*D^(q+1))) :=
    mul_le_mul_of_nonneg_left (by linarith [small2.trans basele]) hd
  have coeffb : Ccoef*(b*D^q+a) ≤ Ccoef*(a+b*D^(q+1)) := mul_le_mul_of_nonneg_left (by linarith) he
  change _ ≤ (2*Cdel+2+Ccoef)*(a+b*D^(q+1))
  nlinarith only [triangle,triangle2,del,delb,suff,exp2,small2,basele,coeff,coeffb]

private theorem rectangle_mono {n p} (P : RowLaw p) {X Y : Set (Vec p)} (h : X ⊆ Y) :
    rectangleMass P n X ≤ rectangleMass P n Y := by
  letI : IsProbabilityMeasure (P:Measure (Vec p)) := P.2
  letI : IsProbabilityMeasure (rowArray n P) := Measure.pi.instIsProbabilityMeasure _
  change (rowArray n P).real _ ≤ (rowArray n P).real _
  exact measureReal_mono (fun x hx => h hx)

private theorem rectangle_union {n p} (P : RowLaw p) (X Y : Set (Vec p)) :
    rectangleMass P n (X∪Y) ≤ rectangleMass P n X + rectangleMass P n Y := by
  letI : IsProbabilityMeasure (P:Measure (Vec p)) := P.2
  letI : IsProbabilityMeasure (rowArray n P) := Measure.pi.instIsProbabilityMeasure _
  change (rowArray n P).real (_ ∪ _) ≤ (rowArray n P).real _+(rowArray n P).real _
  exact measureReal_union_le _ _

/-- Remove remote faces and enlarge trimmed rectangles of small Gaussian mass.
This transfer only needs signed bounds at the trimmed/enlarged rectangles in
the small-mass case, where positivity is available solely for the sample. -/
theorem localize_population {n p} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (s : ℕ)
    (target trimmed retained : Set (Vec p)) (sub : trimmed ⊆ target) (enlarge : trimmed ⊆ retained)
    {E eP eS eSmall : ℝ} (e0 : 0 ≤ eSmall)
    (outside : rectangleMass P n (target\trimmed) ≤ eP)
    (ptrim : |expansion P A target s n - expansion P A trimmed s n| ≤ eS)
    (adjust : trimmed = retained ∨ |expansion P A trimmed s n|+|expansion P A retained s n| ≤ eSmall)
    (local_bd : |rectangleMass P n retained-expansion P A retained s n| ≤ E) :
    |rectangleMass P n target-expansion P A target s n| ≤ E+eP+eS+eSmall := by
  have subset : target ⊆ trimmed∪(target\trimmed) := by intro x hx; by_cases h : x∈trimmed <;> simp [hx,h]
  have mass := (rectangle_mono (n:=n) P subset).trans (rectangle_union (n:=n) P trimmed (target\trimmed))
  have neg := rectangle_mono (n:=n) P sub
  have crop : |rectangleMass P n target-rectangleMass P n trimmed| ≤ eP := by
    rw [abs_of_nonneg (sub_nonneg.mpr neg)]; linarith
  have inside : |rectangleMass P n trimmed-expansion P A trimmed s n| ≤ E+eSmall := by
    rcases adjust with h | h
    · subst retained; linarith
    · have pos : 0 ≤ rectangleMass P n trimmed := ENNReal.toReal_nonneg
      have tail := rectangle_mono (n:=n) P enlarge
      have hret := (abs_le.mp local_bd).2
      have m := abs_sub (rectangleMass P n trimmed) (expansion P A trimmed s n)
      rw [abs_of_nonneg pos] at m
      linarith [le_abs_self (expansion P A retained s n)]
  rw [abs_sub_comm (expansion P A target s n)] at ptrim
  linarith [abs_sub_le (rectangleMass P n target) (rectangleMass P n trimmed) (expansion P A target s n),
            abs_sub_le (rectangleMass P n trimmed) (expansion P A trimmed s n) (expansion P A target s n)]

/-- Named inputs specific to the analytic estimates on an individual retained
box. All constants entering the error are outside the witness, so a uniform
family of witnesses has the same bound. -/
structure RetainedWitness {n p} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (I : Fin p → Set ℝ) (s : ℕ) (b a q K c Cdel Ccoef : ℝ) where
  positivePart : Measure (Vec p)
  negativePart : Measure (Vec p)
  finitePositive : IsFiniteMeasure positivePart
  finiteNegative : IsFiniteMeasure negativePart
  measurableIntervals : ∀ j, MeasurableSet (I j)
  cutoff : ℝ
  cap : ℝ→ℝ
  measurableCap : Measurable cap
  degree : ℕ
  coefficientConstant : ℝ
  degreeConstant : ℝ
  coefficientNonneg : 0≤coefficientConstant
  positiveDegree : 0 < (degree:ℝ)
  boundedDegree : (degree:ℝ) ≤ logCut (b+a)
  degreeBudget : (degree:ℝ)*Real.log (logCut (b+a)) ≤ degreeConstant*logCut (b+a)
  absorbDegree : coefficientConstant*(degree:ℝ) ≤ logCut (b+a)/2
  analytic : RetainedInputs (n:=n) P A I s positivePart negativePart cutoff cap b a q degreeConstant
    coefficientConstant K c degree Cdel Ccoef

/-- Endpoint reduction, small-mass enlargement and a physical certificate for the retained box. -/
def LocalizationInputs {n p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (s : ℕ)
    (b a q K c Cdel Ccoef Cout Ctrim Csmall : ℝ) : Prop :=
  ∀ target, isRectangle target → ∃ (trimmed : Set (Vec p)) (I : Fin p → Set ℝ),
      trimmed ⊆ target ∧ trimmed ⊆ box I ∧
      rectangleMass P n (target\trimmed) ≤ Cout*(a+b*(logCut (b+a))^(q+1)) ∧
      |expansion P A target s n-expansion P A trimmed s n| ≤ Ctrim*(a+b*(logCut (b+a))^(q+1)) ∧
      (trimmed=box I ∨ |expansion P A trimmed s n|+|expansion P A (box I) s n| ≤
        Csmall*(a+b*(logCut (b+a))^(q+1))) ∧
      Nonempty (RetainedWitness (n:=n) P A I s b a q K c Cdel Ccoef)

/-- Conditional all-rectangle result at a fixed n,p. Remote sample probabilities
and signed endpoint/small-box bounds are separate named localization inputs.
The output uses the manuscript's literal statistic and its literal coefficients. -/
theorem all_population_rectangles {n p} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s : ℕ) (b a q K c Cdel Ccoef Cout Ctrim Csmall : ℝ)
    (hb : 0≤b) (ha : 0≤a) (hq : 0≤q) (hr : 0<b+a) (small : b+a≤1)
    (hD : 1≤Real.log (logCut (b+a))) (hK : 0<K) (hc : 0≤c) (hd : 0≤Cdel)
    (he : 0≤Ccoef) (hsm : 0≤Csmall)
    (localize : LocalizationInputs (n:=n) P A s b a q K c Cdel Ccoef Cout Ctrim Csmall) :
    ∀ target, isRectangle target → |rectangleMass P n target-expansion P A target s n| ≤
       (2*Cdel+2+Ccoef+Cout+Ctrim+Csmall)*(a+b*(logCut (b+a))^(q+1)) := by
  intro target ht
  obtain ⟨trim,I,t₁,t₂,out,ptr,adj,⟨w⟩⟩ := localize target ht
  letI := w.finitePositive; letI := w.finiteNegative
  have retained := retained_population (n:=n) P A I w.measurableIntervals s w.positivePart w.negativePart
    w.cutoff w.cap w.measurableCap b a q w.degreeConstant w.coefficientConstant K c w.degree Cdel Ccoef
    hb ha hq hr small w.coefficientNonneg hK hc hd he hD w.positiveDegree w.boundedDegree
    w.degreeBudget w.absorbDegree w.analytic
  have d : 0 ≤ logCut (b+a) := by dsimp [logCut]; linarith [le_max_left 0 (Real.log (b+a)⁻¹)]
  have nneg : 0≤Csmall*(a+b*(logCut (b+a))^(q+1)) :=
    mul_nonneg hsm (add_nonneg ha (mul_nonneg hb (Real.rpow_nonneg d _)))
  have r := localize_population P A s target trim (box I) t₁ t₂ nneg out ptr adj retained
  convert r using 1; ring

/-- The coarse range only needs the individual retained coefficients. No Cramér
condition and no approximation theorem is used in this implication. -/
theorem coarse_population {n p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (target : Set (Vec p)) (s : ℕ) (b a q γ H : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hq : 0 ≤ q) (hγ : 0<γ) (large : γ≤b+a) (hH : 0≤H)
    (coef : ∀ j ∈ range (s-1), |((Real.sqrt n)⁻¹)^(j+1) * signedCoefficient P A target s (j+1)| ≤ H*(1+a)) :
    |rectangleMass P n target-expansion P A target s n| ≤
       ((1+γ⁻¹)*(1+(s-1:ℕ)*H))*(a+b*(logCut (b+a))^(q+1)) := by
  letI : IsProbabilityMeasure (P:Measure (Vec p)) := P.2
  letI : IsProbabilityMeasure (rowArray n P) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have pdiff {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Λ) [IsProbabilityMeasure ν]
      (B : Set Ω) (E : Set Λ) : |μ.real B - ν.real E| ≤ 1 := by
    have ub : μ.real B ≤ 1 := measureReal_le_one
    have vb : ν.real E ≤ 1 := measureReal_le_one
    have un : 0 ≤ μ.real B := ENNReal.toReal_nonneg
    have vn : 0 ≤ ν.real E := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have pr : |rectangleMass P n target-gaussianBoundary A target 0| ≤ 1 :=
    pdiff (rowArray n P) (standardArray p) _ _
  let f := fun j : ℕ => ((Real.sqrt n)⁻¹)^(j+1) * signedCoefficient P A target s (j+1)
  have sumBd : |∑ j ∈ range (s-1), f j| ≤ (s-1 :ℕ)*(H*(1+a)) := by
    calc _ ≤ ∑ j ∈ range (s-1), |f j| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ ∈ range (s-1), H*(1+a) := sum_le_sum coef
         _ = _ := by simp
  have h := abs_sub (rectangleMass P n target-gaussianBoundary A target 0) (∑j ∈ range (s-1),f j)
  have D1 : 1 ≤ logCut (b+a) := by dsimp [logCut]; linarith [le_max_left 0 (Real.log (b+a)⁻¹)]
  let R := a+b*(logCut (b+a))^(q+1)
  have basele : b+a ≤ R := by
    dsimp [R]; linarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow D1 (by linarith : 0≤q+1)) hb]
  have h2 : 1 ≤ γ⁻¹*R := by
    have := mul_le_mul_of_nonneg_left (large.trans basele) (inv_nonneg.mpr hγ.le)
    rwa [inv_mul_cancel₀ hγ.ne'] at this
  have h3 : 1+a ≤ (1+γ⁻¹)*R := by
    calc 1+a ≤ γ⁻¹*R+R := add_le_add h2 ((le_add_of_nonneg_left hb).trans basele)
         _ = _ := by ring
  have h4 : 0 ≤ 1 + ((s-1:ℕ):ℝ)*H := by positivity
  change |rectangleMass P n target-(gaussianBoundary A target 0+∑ j ∈ range (s-1), f j)| ≤ _
  rw [←sub_sub]
  calc _ ≤ (1+((s-1:ℕ):ℝ)*H)*(1+a) := by nlinarith only [h,pr,sumBd,ha]
       _ ≤ (1+((s-1:ℕ):ℝ)*H)*((1+γ⁻¹)*R) := mul_le_mul_of_nonneg_left h3 h4
       _ = _ := by dsimp [R];ring

/-- Uniform analytic inputs, separated from the rate statement itself. Both
cutoff and projection estimates must be derived from precisely the stated
row assumptions; the precision base and error constants are common to all
rows, dimensions and rectangles. -/
structure UniformAnalyticInputs (s : ℕ) (δ M κ K bC ρ : ℝ) where
  γ : ℝ
  thresholdPositive : 0<γ
  thresholdSmall : γ ≤ Real.exp (1-Real.exp 1)
  c : ℝ
  cNonneg : 0≤c
  Cstar : ℝ
  CstarPositive : 0<Cstar
  Cdel : ℝ
  deletionNonneg : 0≤Cdel
  Ccoef : ℝ
  coefNonneg : 0≤Ccoef
  Cout : ℝ
  Ctrim : ℝ
  Csmall : ℝ
  smallNonneg : 0≤Csmall
  H : ℝ
  Hnonneg : 0≤H
  estimates : ∀ (n p : ℕ), 0<n → 0<p → ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l,A i l*A j l)=correl P i j) →
    projectedGap P ⌈Cstar*(1+Real.log n)⌉₊ bC ρ →
    let q : ℝ := s+1+δ
    let b := tailScale n p q
    let a := (wScale n p)^s
    (b+a≤γ → LocalizationInputs (n:=n) P A s b a q K c Cdel Ccoef Cout Ctrim Csmall) ∧
    (γ≤b+a → ∀ T, isRectangle T → ∀ j ∈ range (s-1),
      |((Real.sqrt n)⁻¹)^(j+1)*signedCoefficient P A T s (j+1)| ≤ H*(1+a))

/-- Precise logical status: this is an implication to the *existing*
specification, rather than a proof that its analytic premise follows from
moment, spectral and projected Cramér assumptions. -/
theorem high_order_of_uniform_analytic_inputs {s : ℕ} {δ M κ K bC ρ : ℝ}
    (hδ : 0≤δ) (hK : 0<K) (u : UniformAnalyticInputs s δ M κ K bC ρ) :
    Specification.HighOrderRemainder s δ M κ K bC ρ := by
  let smallC := 2*u.Cdel+2+u.Ccoef+u.Cout+u.Ctrim+u.Csmall
  let coarseC := (1+u.γ⁻¹)*(1+((s-1:ℕ):ℝ)*u.H)
  let C := 1+|smallC|+|coarseC|
  refine ⟨C,u.Cstar,by dsimp [C]; positivity,u.CstarPositive,?_⟩
  intro n p hn hp P A hrow hm hspec fac hgap T hT
  let q : ℝ := s+1+δ
  let a := (wScale n p)^s
  let b := tailScale n p q
  have hq : 0≤q := by dsimp [q];positivity
  have ellpos : 0<ell p := by
    have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
    dsimp [ell]; linarith [Real.log_nonneg hp1]
  have bp : 0<b := by dsimp [b,tailScale]; positivity
  have an : 0≤a := by dsimp [a,wScale]; positivity
  have rpos : 0<b+a := by linarith
  have D1 : 1 ≤ logCut (b+a) := by dsimp [logCut];linarith [le_max_left 0 (Real.log (b+a)⁻¹)]
  have nonneg : 0≤a+b*(logCut (b+a))^(q+1) := add_nonneg an (mul_nonneg bp.le (Real.rpow_nonneg (zero_le_one.trans D1) _))
  have facts := u.estimates n p hn hp P A hrow hm hspec fac hgap
  change |rectangleMass P n T-expansion P A T s n| ≤ C*(a+b*(logCut (b+a))^(q+1))
  by_cases sml : b+a ≤ u.γ
  · have thresh := sml.trans u.thresholdSmall
    have hlog := Real.log_le_log rpos thresh
    rw [Real.log_exp] at hlog
    have de : Real.exp 1 ≤ logCut (b+a) := by
      dsimp [logCut]; rw [Real.log_inv]; linarith [le_max_right 0 (-Real.log (b+a))]
    have bigD : 1 ≤ Real.log (logCut (b+a)) := by simpa using Real.log_le_log (Real.exp_pos 1) de
    have rle : b+a ≤ 1 := thresh.trans (Real.exp_le_one_iff.mpr (by linarith [Real.add_one_le_exp 1]))
    have h := all_population_rectangles (n:=n) P A s b a q K u.c u.Cdel u.Ccoef u.Cout u.Ctrim u.Csmall
      bp.le an hq rpos rle bigD hK u.cNonneg u.deletionNonneg u.coefNonneg u.smallNonneg (facts.1 sml) T hT
    exact h.trans (mul_le_mul_of_nonneg_right (show smallC ≤ C by dsimp [C]; linarith [le_abs_self smallC,abs_nonneg coarseC]) nonneg)
  · have large := le_of_not_ge sml
    have h := coarse_population (n:=n) P A T s b a q u.γ u.H bp.le an hq u.thresholdPositive large u.Hnonneg (facts.2 large T hT)
    exact h.trans (mul_le_mul_of_nonneg_right (show coarseC ≤ C by dsimp [C]; linarith [le_abs_self coarseC,abs_nonneg smallC]) nonneg)

end SelfNormalized.PopulationAssembly
