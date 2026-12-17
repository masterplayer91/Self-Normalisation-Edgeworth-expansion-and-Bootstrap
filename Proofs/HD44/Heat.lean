import Wild45.Base

-- OrdinaryWildThreeHalves.lean, lines 9835 to 11391
noncomputable section

namespace WildCountSupport.Experiments
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
abbrev RowLaw (p : ℕ) := ProbabilityMeasure (Fin p → ℝ)

end WildCountSupport.Experiments

namespace WildCountSupport.Specification
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
open WildCountSupport.Experiments
abbrev Vec (p : ℕ) := Fin p → ℝ
def correl {p} (P : RowLaw p) (i j : Fin p) : ℝ :=
  ∫ x, x i * x j ∂(P : Measure (Vec p))
def standardRows {p} (P : RowLaw p) : Prop :=
  ∀ j, (∫ x, x j ∂(P : Measure (Vec p))) = 0 ∧ correl P j j = 1
def spectralBounds {p} (P : RowLaw p) (κ K : ℝ) : Prop :=
  ∀ z : Vec p, κ * (∑ i, z i ^ 2) ≤ (∑ i, ∑ j, z i * correl P i j * z j) ∧
             (∑ i, ∑ j, z i * correl P i j * z j) ≤ K * (∑ i, z i ^ 2)

end WildCountSupport.Specification

namespace WildCountSupport.ScalarEdgeworth
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
def density : ℝ → ℝ := gaussianPDFReal 0 1

def gaussianCdf (x : ℝ) : ℝ := ((gaussianReal 0 1) (Iic x)).toReal

theorem cdf_eq_integral (x : ℝ) : gaussianCdf x = ∫ t in Iic x, density t := by
  unfold gaussianCdf density
  rw [gaussianReal_apply_eq_integral _ (by norm_num : (1 : NNReal) ≠ 0)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg 0 1 t)

theorem density_closed (x : ℝ) :
    density x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2)/2) := by
  simp [density, gaussianPDFReal]

theorem density_derivative (x : ℝ) :
    HasDerivAt density (-x * density x) x := by
  have he : HasDerivAt (fun t : ℝ => -(t ^ 2)/2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 2) using 1; simp; ring
  have h := he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  · funext y; exact density_closed y
  · rw [density_closed]; ring

theorem cdf_derivative (x : ℝ) : HasDerivAt gaussianCdf (density x) x := by
  have hf : Integrable density := integrable_gaussianPDFReal 0 1
  have hc : Continuous density := continuous_iff_continuousAt.mpr fun t => (density_derivative t).continuousAt
  have eq : gaussianCdf = fun y => (∫ t in (0:ℝ)..y, density t) + gaussianCdf 0 := by
    funext y
    rw [cdf_eq_integral, cdf_eq_integral]
    have h := intervalIntegral.integral_Iic_sub_Iic (a := (0:ℝ)) (b := y) hf.integrableOn hf.integrableOn
    linarith
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

end WildCountSupport.ScalarEdgeworth

namespace WildCountSupport.RectangleSieve
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
/-- The signed masses of the (disjoint) exact patterns of violated coordinates.
No independence is used, and weights may be negative. -/
abbrev Weights (p : ℕ) := Finset (Fin p) → ℝ

/-- Signed mass of the intersection of the violations indexed by J. -/
def intersection {p : ℕ} (w : Weights p) (J : Finset (Fin p)) : ℝ :=
  ∑ B, w B * (if J ⊆ B then 1 else 0)
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Restriction of an arbitrary finite measure to the finite algebra of face patterns. -/
noncomputable def atoms {p : ℕ} (μ : Measure Ω) (bad : Ω → Finset (Fin p)) : Weights p :=
  fun B => μ.real (bad ⁻¹' {B})

theorem atoms_intersection {p : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (bad : Ω → Finset (Fin p)) (hb : ∀ B, MeasurableSet (bad ⁻¹' {B}))
    (J : Finset (Fin p)) :
    intersection (atoms μ bad) J = μ.real {x | J ⊆ bad x} := by
  classical
  unfold intersection atoms
  simp only [mul_ite, mul_one, mul_zero, ←sum_filter]
  rw [sum_measureReal_preimage_singleton _ (fun b _ => hb b)]
  congr 1; ext x
  simp

end WildCountSupport.RectangleSieve

namespace WildCountSupport.Cramer
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The characteristic transform of an arbitrary measurable real row phase.
For a vector row the phase is the inner product with its frequency. -/
noncomputable def phi (μ : Measure Ω) (f : Ω → ℝ) : ℂ :=
  ∫ x, Complex.exp ((f x : ℂ)*Complex.I) ∂μ
/-- Independent coordinate characteristic transforms factor for arbitrary
phases. This includes each phase s_j X_j + t_j (X_j²−1). -/
theorem independent_phases {ι : Type*} [Fintype ι] {X : ι → Type*}
    [m : ∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (f : ∀ i, X i → ℝ) :
    phi (Measure.pi μ) (fun x => ∑ i, f i (x i)) = ∏ i, phi (μ i) (f i) := by
  letI : (i : ι) → MeasureSpace (X i) := fun i => ⟨μ i⟩
  letI : (i : ι) → IsProbabilityMeasure (volume : Measure (X i)) := fun i =>
    inferInstanceAs (IsProbabilityMeasure (μ i))
  unfold phi
  simp_rw [Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  exact integral_fintype_prod_eq_prod ι (fun i x => Complex.exp ((f i x : ℂ)*Complex.I))

end WildCountSupport.Cramer

namespace WildCountSupport.ShiftedInversion
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
abbrev V (k:ℕ) := Fin k → ℝ
def freq (k:ℕ) := Measure.pi (fun _:Fin k=>gaussianReal 0 1)
instance probability (k:ℕ) : IsProbabilityMeasure (freq k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _:Fin k=>gaussianReal 0 1)))
def dot {k:ℕ} (a x:V k) : ℝ := ∑ j,a j*x j
private def wave (t:ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
private theorem gaussian_wave (v:ℝ) : (∫ z:ℝ,wave (v*z) ∂gaussianReal 0 1)=(Real.exp (-v^2/2):ℂ) := by
  have eq : (∫ z:ℝ,wave (v*z) ∂gaussianReal 0 1)=charFun (gaussianReal 0 1) v := by
    rw [charFun_apply_real];apply integral_congr_ae;exact ae_of_all _ fun x=>by simp [wave,mul_comm]
  rw [eq,charFun_gaussianReal,Complex.ofReal_exp]
  congr 1;push_cast;ring

theorem gaussian_kernel_fourier {k:ℕ} (x:V k) :
    (∫ z,wave (dot x z) ∂freq k)=(Real.exp (-dot x x/2):ℂ) := by
  have e:=WildCountSupport.Cramer.independent_phases (fun _:Fin k=>gaussianReal 0 1) (fun j z=>x j*z)
  change (∫ z,wave (dot x z) ∂freq k)=∏ j,(∫ z,wave (x j*z) ∂gaussianReal 0 1) at e
  rw [e]
  simp_rw [gaussian_wave]
  rw [←Complex.ofReal_prod,←Real.exp_sum]
  congr 2
  unfold dot
  rw [←Finset.sum_div,←Finset.sum_neg_distrib]
  ring_nf

end WildCountSupport.ShiftedInversion

namespace WildCountSupport.ProjectedSandwich
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
open WildCountSupport.ShiftedInversion
abbrev V (k : ℕ) := Fin k → ℝ
def factorLaw {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Measure (V k) :=
  (freq k).map A.mulVec

private theorem measurable_matrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Measurable A.mulVec := by unfold Matrix.mulVec dotProduct; fun_prop
theorem factorLaw_marginal {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (diag : ∀j,(A*A.transpose) j j=1) (j:Fin k) :
    (factorLaw A).map (fun x=>x j)=gaussianReal 0 1 := by
  rw [factorLaw,Measure.map_map (measurable_pi_apply j) (measurable_matrix A)]
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_apply_real,integral_map (by fun_prop : AEMeasurable _ (freq k)) (Measurable.aestronglyMeasurable <| by fun_prop),
      charFun_gaussianReal]
  let row : V k := fun i=>t*A j i
  have d (z:V k) : dot row z=(A.mulVec z j)*t := by
    dsimp [row,dot,Matrix.mulVec,dotProduct]
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
  have u : dot row row=t^2 := by
    dsimp [row,dot]
    have b : (∑i,A j i * A j i)=1 := by simpa [Matrix.mul_apply] using diag j
    trans (t^2)*(∑i,A j i*A j i)
    · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    rw [b,mul_one]
  have L:= gaussian_kernel_fourier row
  change (∫ z,Complex.exp ((dot row z:ℂ)*Complex.I) ∂freq k)=_ at L
  rw [u] at L
  simp_rw [d] at L
  convert L using 1
  · apply integral_congr_ae;filter_upwards with z
    simp [Complex.ofReal_mul,mul_comm,mul_left_comm]
  · rw [Complex.ofReal_exp];congr 1;push_cast;ring

end WildCountSupport.ProjectedSandwich

namespace WildCountSupport.PositiveScalar
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
private abbrev normal := gaussianReal 0 1
private def E (c t : ℝ) := exp (c*t + t^2/2)

private theorem G (c : ℝ) : mgf (fun x : ℝ => x+c) normal = E c := by
  funext t
  have h := mgf_gaussianReal (p:=normal) (μ:=c) (v:=(1:ℝ≥0)) (X:=fun x:ℝ => x+c)
    (by simpa using gaussianReal_map_add_const (μ:=0) (v:=(1:ℝ≥0)) c) t
  simpa [E] using h

private theorem all_integrable (c : ℝ) : integrableExpSet (fun x : ℝ => x+c) normal = univ := by
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun x : ℝ => exp (t*(x+c))) normal
  by_contra h
  have H := congrFun (G c) t
  simp only [mgf,integral_undef h,E] at H
  exact (exp_ne_zero _) H.symm
private theorem derivE (c t : ℝ) : HasDerivAt (E c) (E c t * (c+t)) t := by
  have h := (((hasDerivAt_id t).const_mul c).add (((hasDerivAt_id t).pow 2).div_const 2)).exp
  convert h using 1; simp only [E,id_eq]; ring

private theorem deriv1 (c t : ℝ) :
    HasDerivAt (fun y => E c y*(c+y)) (E c t*((c+t)^2+1)) t := by
  have h := (derivE c t).mul ((hasDerivAt_id t).const_add c)
  convert h using 1; simp only [id_eq]; ring

theorem normal_second : (∫x:ℝ,x^2 ∂gaussianReal 0 1)=1:=by
  have hi:0∈interior (integrableExpSet (fun x:ℝ=>x+(0:ℝ)) normal):=by rw [all_integrable,interior_univ];trivial
  have b:=iteratedDeriv_mgf_zero hi 2
  rw [G] at b
  have d0 : deriv (E 0)=(fun y=>E 0 y*(0+y)):=funext (fun y=>(derivE 0 y).deriv)
  have d1 : deriv (deriv (E 0))=(fun y=> E 0 y*((0+y)^2+1)):=by rw [d0];exact funext (fun y=>(deriv1 0 y).deriv)
  rw [iteratedDeriv_succ,iteratedDeriv_one,d1] at b
  simpa [E,normal] using b.symm
private abbrev col (μ : Measure ℝ) (m : ℕ) := Measure.pi (fun _ : Fin m=> μ)
private def val {m : ℕ} (i : Fin m) (x : Fin m→ℝ) := x i
theorem eval_preserve (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ} (i : Fin m) :
    MeasurePreserving (val i) (col μ m) μ := by
  classical
  have hval : Measurable (val i) := measurable_pi_apply i
  constructor
  · exact hval
  · ext S hS
    rw [Measure.map_apply hval hS]
    change (Measure.pi (fun _ : Fin m=> μ)) ((Function.eval i : (Fin m → ℝ) → ℝ) ⁻¹' S) = μ S
    rw [← univ_pi_update_univ,Measure.pi_pi]
    have hfun (j : Fin m) : μ (Function.update (fun _ : Fin m=>univ) i S j) =
        if j=i then μ S else 1 := by by_cases h : j=i <;> simp [h,Function.update]
    simp only [hfun,Finset.prod_ite_eq',Finset.mem_univ,if_true]

end WildCountSupport.PositiveScalar

namespace WildCountSupport.EmpiricalGram
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
variable {d:ℕ} {Ω:Type*} [MeasurableSpace Ω]
def form (C:Fin d→Fin d→ℝ) (z:Fin d→ℝ) := ∑i,∑j,(z i*z j)*C i j
def empiricalGram {n:ℕ} (f:Fin d→Ω→ℝ) (x:Fin n→Ω) (i j:Fin d) := ∑k,f i (x k)*f j (x k)
omit [MeasurableSpace Ω] in
theorem gram_sample_form {n:ℕ} (f:Fin d→Ω→ℝ) (x:Fin n→Ω) (z:Fin d→ℝ) :
    form (empiricalGram f x) z=∑k,(∑i,z i*f i (x k))^2 := by
  simp only [form,empiricalGram,pow_two,Finset.mul_sum,Finset.sum_mul]
  calc
    ∑i,∑j,∑k,z i*z j*(f i (x k)*f j (x k))
        = ∑i,∑k,∑j,z i*z j*(f i (x k)*f j (x k)) := by apply sum_congr rfl;intro i _;rw [sum_comm]
    _ = ∑k,∑i,∑j,z i*z j*(f i (x k)*f j (x k)) := by rw [sum_comm]
    _ = _ := by apply sum_congr rfl;intro k _;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

end WildCountSupport.EmpiricalGram

namespace WildCountSupport.ProjectionSummation
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
open WildCountSupport.RectangleSieve
/-- The exponential generating function of the number of violated faces, written
in terms of its exact-pattern probabilities. -/
def countMoment {p : ℕ} (G : Weights p) (z : ℝ) : ℝ :=
  ∑ T, G T * (1+z)^T.card
/-- The only two specializations of the Gaussian product inequality required by
reconstruction: interval indicators and the binary transform of the exit count. -/
structure CountHolder {p : ℕ} (G : Weights p) (s : Fin p → ℝ) (K : ℝ) : Prop where
  zeroCount : G ∅ ≤ ∏ j, (1-s j)^(K⁻¹)
  transform : ∀ z : ℝ, 0 ≤ z → countMoment G z ≤
     ∏ j, (1+(((1+z)^K)-1)*s j)^(K⁻¹)

private theorem prod_exp_bound {p : ℕ} {K : ℝ} (hK : 0<K)
    (u : Fin p → ℝ) (hu : ∀ j, -1 ≤ u j) :
    ∏ j, (1+u j)^(K⁻¹) ≤ Real.exp ((∑ j, u j)/K) := by
  calc
    _ ≤ ∏ j, Real.exp ((u j)/K) := by
      refine prod_le_prod (fun j _ => Real.rpow_nonneg (by linarith [hu j]) _) (fun j _ => ?_)
      rw [div_eq_mul_inv,Real.exp_mul]
      apply Real.rpow_le_rpow (by linarith [hu j]) _ (inv_nonneg.mpr hK.le)
      linarith [Real.add_one_le_exp (u j)]
    _ = _ := by rw [Finset.sum_div, Real.exp_sum]

/-- The CDP inequality on a retained hyper-rectangle implies an explicit
Gaussian exit-count bound at *every* nonnegative tilt. -/
theorem countHolder_estimate {p : ℕ} (G : Weights p) (s : Fin p → ℝ) (K D z : ℝ)
    (hK : 0<K) (hs : ∀ j, 0≤s j ∧ s j≤1) (hz : 0≤z)
    (retain : Real.exp (-(4*D)) ≤ G ∅) (hh : CountHolder G s K) :
    countMoment G z ≤ Real.exp ((4*((1+z)^K-1))*D) := by
  have h1 := prod_exp_bound hK (fun j => -s j) (fun j => by dsimp; linarith [(hs j).2])
  simp only [← sub_eq_add_neg, sum_neg_distrib] at h1
  have hl := Real.exp_le_exp.mp ((retain.trans hh.zeroCount).trans h1)
  have totals : (∑j, s j)/K ≤ 4*D := by rw [neg_div] at hl; linarith
  let a := ((1+z)^K-1)
  have ha : 0≤a := by
    have base : (1:ℝ) ≤ 1+z := by linarith
    have := Real.rpow_le_rpow zero_le_one base hK.le
    simpa [a] using (sub_nonneg.mpr (by simpa using this) : 0≤(1+z)^K-1)
  have h2 := prod_exp_bound hK (fun j => a*s j) (fun j => by change -1 ≤ a*s j; linarith [mul_nonneg ha (hs j).1])
  refine (hh.transform z hz).trans (h2.trans (Real.exp_le_exp.mpr ?_))
  rw [←mul_sum,mul_div_assoc]
  have := mul_le_mul_of_nonneg_left totals ha
  calc _ ≤ a*(4*D) := this
       _ = _ := by dsimp [a]; ring
/-- Exact identity between the finite atom generating polynomial and the
expectation of the exit count on the actual sample space. -/
theorem countMoment_integral {p} {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω)
    [IsFiniteMeasure G] (bad : Ω → Finset (Fin p))
    (hbad : ∀ T, MeasurableSet (bad ⁻¹' {T})) (z : ℝ) :
    countMoment (atoms G bad) z = ∫ x, (1+z)^(bad x).card ∂G := by
  classical
  let f := fun (T : Finset (Fin p)) => (bad ⁻¹' {T}).indicator (fun _ => (1+z)^T.card)
  have hz (x : Ω) : ∑ T, f T x = (1+z)^(bad x).card := by
    simp [f,Set.indicator_apply,Set.mem_preimage]
  calc
    _ = ∑ T, ∫ x, f T x ∂G := by
      apply sum_congr rfl; intro T _
      simp [f,atoms,integral_indicator_const _ (hbad T)]
    _ = ∫ x, ∑ T, f T x ∂G := (integral_finset_sum _ (fun T _ => (integrable_const _).indicator (hbad T))).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hz)

/-- Coordinates in which the sample falls in the given exit set. -/
def exitPattern {p : ℕ} {X : Type*} (exit : Fin p → Set X) (x : Fin p → X) : Finset (Fin p) :=
  by classical exact univ.filter fun j => x j ∈ exit j

theorem exitPattern_preimage {p : ℕ} {X : Type*} (exit : Fin p → Set X)
    (T : Finset (Fin p)) :
    exitPattern exit ⁻¹' {T} = Set.univ.pi (fun j => if j ∈ T then exit j else (exit j)ᶜ) := by
  classical
  ext x; rw [Set.mem_univ_pi]; change (exitPattern exit x = T) ↔ _
  constructor
  · intro e j
    have h : j ∈ exitPattern exit x ↔ j ∈ T := by rw [e]
    simp only [exitPattern,Finset.mem_filter,Finset.mem_univ,true_and] at h
    split <;> rename_i hj
    · exact h.mpr hj
    · exact fun hx => hj (h.mp hx)
  · intro hall; ext j
    have h := hall j
    by_cases hj : j ∈ T <;> simpa [exitPattern,hj] using h

end WildCountSupport.ProjectionSummation

namespace WildCountSupport.PopulationAssembly
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
open WildCountSupport.RectangleSieve WildCountSupport.Specification WildCountSupport.ProjectionSummation
def violations {p : ℕ} (I : Fin p → Set ℝ) (x : Vec p) := exitPattern (fun j => (I j)ᶜ) x
theorem measurable_pattern {p} (I : Fin p → Set ℝ) (hI : ∀ j, MeasurableSet (I j))
    (T : Finset (Fin p)) : MeasurableSet (violations I ⁻¹' {T}) := by
  unfold violations
  rw [exitPattern_preimage]
  refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
  split <;> simp [hI,(hI i).compl]
def correlatedObservation {p} (A : Matrix (Fin p) (Fin p) ℝ) (g : Vec p) : Vec p :=
  fun j => ∑ l, A j l*g l
def standardArray (p : ℕ) : Measure (Vec p) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
def gaussianWeight {p} (A : Matrix (Fin p) (Fin p) ℝ) (I : Fin p → Set ℝ) :=
  atoms (standardArray p) (fun g => violations I (correlatedObservation A g))

end WildCountSupport.PopulationAssembly

section

namespace WildCountSupport.GaussianHolderHeat
open Finset Real Filter MeasureTheory Specification Experiments
open scoped BigOperators Topology

/-- Positive product of heat profiles, written in logarithmic coordinates. -/
def product {p} (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (z : Vec p) :=
  Real.exp (∑ j, ψ j t (z j))

def line {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p) (x : ℝ) : Vec p :=
  fun j => z j + A j l*x

private theorem lineD {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p) (x : ℝ) (j : Fin p) :
    HasDerivAt (fun y => line A l z y j) (A j l) x := by
  simpa [line] using ((hasDerivAt_id x).const_mul (A j l)).const_add (z j)

private theorem position {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t x : ℝ) (b : Fin p → ℝ → ℝ)
    (hψ : ∀ j y, HasDerivAt (ψ j t) (b j y) y) :
    HasDerivAt (fun y => product ψ t (line A l z y))
      (product ψ t (line A l z x)*(∑ j, b j (line A l z x j)*A j l)) x := by
  apply HasDerivAt.exp
  exact HasDerivAt.sum (fun j _ => (hψ j _).comp x (lineD A l z x j))

private theorem curvature {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (b : Fin p → ℝ → ℝ) (c : Fin p → ℝ)
    (hψ : ∀ j y, HasDerivAt (ψ j t) (b j y) y)
    (h2 : ∀ j, HasDerivAt (b j) (c j) (z j)) :
    deriv (deriv (fun y => product ψ t (line A l z y))) 0 =
      product ψ t z*((∑ j, b j (z j)*A j l)^2 + ∑ j, c j*(A j l)^2) := by
  have eqD : deriv (fun y => product ψ t (line A l z y)) =
             (fun x => product ψ t (line A l z x)*(∑ j, b j (line A l z x j)*A j l)) :=
    funext (fun x => (position A l z ψ t x b hψ).deriv)
  rw [eqD]
  have second : HasDerivAt (fun x => ∑ j, b j (line A l z x j)*A j l)
      (∑ j, c j*A j l*A j l) 0 := by
    apply HasDerivAt.sum; intro j _
    have h : HasDerivAt (b j) (c j) (line A l z 0 j) := by simpa [line] using h2 j
    exact (h.comp 0 (lineD A l z 0 j)).mul_const _
  have h := ((position A l z ψ t 0 b hψ).mul second).deriv
  simp [line] at h
  convert h using 1
  · have sum : (∑ j, c j*A j l*A j l) = ∑ j, c j*(A j l)^2 :=
      sum_congr rfl (fun j _ => by ring)
    have l0 : line A l z 0=z := by funext i; simp [line]
    rw [sum,l0]; ring

/-- The carré-du-champ term in the Gaussian product inequality is nonnegative
under the actual upper spectral bound on the row covariance and normalized
marginals. This is a differential inequality for genuine second derivatives
of the positive product; it is uniform in the number of coordinates. -/
theorem product_heat_supersolution {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {κ K : ℝ} (row : standardRows P) (spec : spectralBounds P κ K)
    (factor : ∀ i j,(∑ l,A i l*A j l)=correl P i j)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (z : Vec p)
    (b : Fin p → ℝ → ℝ) (c v : Fin p → ℝ)
    (timeDer : ∀ j, HasDerivAt (fun u => ψ j u (z j)) (v j) t)
    (spaceDer : ∀ j y, HasDerivAt (ψ j t) (b j y) y)
    (curvDer : ∀ j, HasDerivAt (b j) (c j) (z j))
    (scalarHeat : ∀ j, 2*v j = c j + K*(b j (z j))^2) :
    0 ≤ 2*deriv (fun u => product ψ u z) t - ∑ l, deriv (deriv (fun y => product ψ t (line A l z y))) 0 := by
  let d := fun j => b j (z j)
  have tm := (HasDerivAt.sum (u:=univ) (fun j _ => timeDer j)).exp.deriv
  change deriv (fun u => product ψ u z) t = product ψ t z*(∑ j, v j) at tm
  rw [tm]
  simp_rw [curvature A _ z ψ t b c spaceDer curvDer]
  rw [←mul_sum,Finset.sum_add_distrib]
  have diag : ∀ i, ∑l,(A i l)^2=1 := by
    intro i; simpa [pow_two] using (factor i i).trans (row i).2
  have curv : (∑ l,∑ j,c j*(A j l)^2)=∑ j,c j := by
    rw [sum_comm];simp_rw [←mul_sum,diag,mul_one]
  have gram : (∑l,(∑j,d j*A j l)^2) = ∑i,∑j,d i*correl P i j*d j := by
    have h := EmpiricalGram.gram_sample_form (f:=fun j l => A j l) (x:=fun l : Fin p => l) (z:=d)
    rw [←h]
    unfold EmpiricalGram.form EmpiricalGram.empiricalGram
    simp only [id_eq,factor]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  have tcalc : 2*(∑ j,v j) = (∑ j,c j)+K*∑ j,(d j)^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]; exact sum_congr rfl (fun j _ => scalarHeat j)
  have ps := (spec d).2
  change 0 ≤ 2*(product ψ t z*(∑ j,v j))-product ψ t z*((∑ l,(∑ j,d j*A j l)^2)+(∑ l,∑ j,c j*(A j l)^2))
  rw [curv,gram]
  have ep : 0≤product ψ t z := (Real.exp_pos _).le
  nlinarith only [mul_le_mul_of_nonneg_left ps ep, congrArg (fun x => product ψ t z*x) tcalc]

/-- Column Laplacian for the physical Gaussian factor. -/
theorem column_curvature {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (b : Fin p → ℝ → ℝ) (c : Fin p → ℝ)
    (hψ : ∀ j y, HasDerivAt (ψ j t) (b j y) y)
    (h2 : ∀ j, HasDerivAt (b j) (c j) (z j)) :
    deriv (deriv (fun y => product ψ t (line A l z y))) 0 =
      product ψ t z*((∑ j, b j (z j)*A j l)^2 + ∑ j, c j*(A j l)^2) :=
  curvature A l z ψ t b c hψ h2

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open Real Finset ScalarEdgeworth Specification Experiments
open scoped BigOperators

/-- Differentiated scalar heat data. The time and space derivatives here are
actual calculus derivatives at the chosen time, with the usual heat equation. -/
structure ScalarHeat (F : ℝ → ℝ → ℝ) (t : ℝ) where
  dx : ℝ → ℝ
  dxx : ℝ → ℝ
  dt : ℝ → ℝ
  first : ∀ x, HasDerivAt (F t) (dx x) x
  second : ∀ x, HasDerivAt dx (dxx x) x
  time : ∀ x, HasDerivAt (fun u => F u x) (dt x) t
  heat : ∀ x, 2*dt x=dxx x

def halfSpace (a t x : ℝ) := gaussianCdf ((a-x)/Real.sqrt t)

/-- The actual normal heat transform of a half-line. The exact formula also
provides the physical profiles for intervals and their two exterior tails. -/
def halfspace_heat (a t : ℝ) (ht : 0<t) : ScalarHeat (halfSpace a) t := by
  let r := Real.sqrt t
  let θ := fun x => (a-x)/r
  have hr : r≠0 := (Real.sqrt_pos.mpr ht).ne'
  have hθ (x : ℝ) : HasDerivAt θ (-1/r) x := by
    simpa [θ] using ((hasDerivAt_id x).const_sub a).div_const r
  refine ⟨fun x => -density (θ x)/r, fun x => -(θ x)*density (θ x)/r^2,
    fun x => -(θ x)*density (θ x)/(2*r^2), ?_, ?_, ?_, ?_⟩
  · intro x
    convert (cdf_derivative (θ x)).comp x (hθ x) using 1
    dsimp [θ];ring
  · intro x
    convert (((density_derivative (θ x)).comp x (hθ x)).neg.div_const r) using 1
    ring
  · intro x
    have hd := (hasDerivAt_const t (a-x)).div (Real.hasDerivAt_sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne'
    have h := (cdf_derivative (θ x)).comp t hd
    convert h using 1
    dsimp [θ,r];field_simp [(Real.sqrt_pos.mpr ht).ne'];ring
  · intro x;ring

def ScalarHeat.constant (c t : ℝ) : ScalarHeat (fun _ _ => c) t :=
  ⟨0,0,0,fun x => hasDerivAt_const x c, fun x => hasDerivAt_const x 0,
    fun _ => hasDerivAt_const t c, fun _ => by simp⟩

def ScalarHeat.lin {F G : ℝ → ℝ → ℝ} {t : ℝ} (hF : ScalarHeat F t)
    (hG : ScalarHeat G t) (a : ℝ) : ScalarHeat (fun u x => F u x+a*G u x) t := by
  refine ⟨fun x => hF.dx x+a*hG.dx x,fun x => hF.dxx x+a*hG.dxx x,
    fun x => hF.dt x+a*hG.dt x,fun x => (hF.first x).add ((hG.first x).const_mul a),
    fun x => (hF.second x).add ((hG.second x).const_mul a),
    fun x => (hF.time x).add ((hG.time x).const_mul a),fun x => ?_⟩
  dsimp only; rw [←hF.heat x,←hG.heat x]; ring

/-- All scalar profiles needed for Gaussian Hölder on a bounded interval are in
this class, including strictly positive regularizations of its indicator. -/
def intervalProfile (u v a b t x : ℝ) := (u + v*halfSpace b t x) + (-v)*halfSpace a t x

def interval_heat (u v a b t : ℝ) (ht : 0<t) : ScalarHeat (intervalProfile u v a b) t :=
  ((ScalarHeat.constant u t).lin (halfspace_heat b t ht) v).lin (halfspace_heat a t ht) (-v)

/-- The logarithmic change of the scalar heat equation gives the precise
quadratic gradient term needed in the product supersolution. -/
theorem log_heat {F : ℝ → ℝ → ℝ} {t K : ℝ} (hK : 0<K) (h : ScalarHeat F t)
    (pos : ∀ x, 0<F t x) :
    let ψ := fun u x => Real.log (F u x)/K
    let b := fun x => (h.dx x /F t x)/K
    let c := fun x => ((h.dxx x*F t x-(h.dx x)^2)/(F t x)^2)/K
    let v := fun x => (h.dt x/F t x)/K
    (∀ x, HasDerivAt (fun u => ψ u x) (v x) t) ∧ (∀ x, HasDerivAt (ψ t) (b x) x) ∧
    (∀ x, HasDerivAt b (c x) x) ∧ (∀ x, 2*v x = c x+K*(b x)^2) := by
  dsimp only
  refine ⟨fun x=> ((h.time x).log (pos x).ne').div_const K,
      fun x => ((h.first x).log (pos x).ne').div_const K,fun x => ?_,fun x => ?_⟩
  · simpa only [pow_two] using ((h.second x).div (h.first x) (pos x).ne').div_const K
  · rw [←h.heat x];field_simp [hK.ne',(pos x).ne'];ring

/-- The heat-flow differential inequality instantiated with the actual
normal-CDF formulas on all coordinates. No scalar heat input is assumed. -/
theorem gaussian_interval_heat_supersolution {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (spec : spectralBounds P κ K)
    (factor : ∀ i j,(∑ l,A i l*A j l)=correl P i j)
    (u v a b z : Vec p) (t : ℝ) (ht : 0<t) (pos : ∀ i x, 0 < intervalProfile (u i) (v i) (a i) (b i) t x) :
    let ψ := fun i τ x => Real.log (intervalProfile (u i) (v i) (a i) (b i) τ x)/K
    0 ≤ 2*deriv (fun τ => product ψ τ z) t - ∑ l, deriv (deriv (fun y => product ψ t (line A l z y))) 0 := by
  let H := fun i => interval_heat (u i) (v i) (a i) (b i) t ht
  have F := fun i => log_heat hK (H i) (pos i)
  apply product_heat_supersolution P A row spec factor _ _ _ _ _ _
  · exact fun j => (F j).1 (z j)
  · exact fun j => (F j).2.1
  · exact fun j => (F j).2.2.1 (z j)
  · exact fun j => (F j).2.2.2 (z j)

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open MeasureTheory ProbabilityTheory ScalarEdgeworth Specification PopulationAssembly Real Filter
open scoped BigOperators

private theorem gaussian_score_integrable : Integrable (fun x => -x*density x) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).const_mul (-(Real.sqrt (2*Real.pi))⁻¹)
  convert h using 1
  funext x
  rw [density_closed]
  ring_nf

/-- Scalar Gaussian integration by parts at a bounded differentiable test with
bounded measurable derivative, obtained from Lebesgue integration by parts. -/
theorem scalar_stein (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x)
    (m : Measurable f') (b : ∃ C, ∀ x, ‖f x‖ ≤ C) (b' : ∃ C, ∀ x, ‖f' x‖ ≤ C) :
    (∫ x, f' x ∂gaussianReal 0 1) = ∫ x, x*f x ∂gaussianReal 0 1 := by
  have df : Differentiable ℝ f := fun x => (h x).differentiableAt
  have fden : Integrable (fun x => density x*f x) := by
    simpa [mul_comm] using (integrable_gaussianPDFReal 0 1).bdd_mul df.continuous.aestronglyMeasurable b
  have dden : Integrable (fun x => density x*f' x) := by
    simpa [mul_comm] using (integrable_gaussianPDFReal 0 1).bdd_mul m.aestronglyMeasurable b'
  have sden : Integrable (fun x => (-x*density x)*f x) := by
    simpa [mul_comm] using gaussian_score_integrable.bdd_mul df.continuous.aestronglyMeasurable b
  have ib := integral_mul_deriv_eq_deriv_mul_of_integrable density_derivative h dden sden fden
  simp_rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0), smul_eq_mul]
  change (∫x, density x*f' x) = ∫x, density x*(x*f x)
  rw [ib,←integral_neg]
  exact integral_congr_ae (Eventually.of_forall (fun x => by ring))

/-- Integration by parts for a single latent coordinate of the actual product
standard Gaussian. All remaining coordinates are held fixed inside the scalar
identity. -/
theorem coordinate_stein {p : ℕ} (j : Fin (p+1)) (F Fx : Vec (p+1) → ℝ)
    (hF : Measurable F) (hFx : Measurable Fx)
    (bound : ∃ C, ∀ x, ‖F x‖≤C) (bound' : ∃ C, ∀ x, ‖Fx x‖≤C)
    (spatial : ∀ (rest : Vec p) x, HasDerivAt (fun y => F (j.insertNth y rest)) (Fx (j.insertNth x rest)) x) :
    (∫ g, Fx g ∂standardArray (p+1)) = ∫ g, g j*F g ∂standardArray (p+1) := by
  classical
  let ν := gaussianReal 0 1
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) j
  have hpres := (measurePreserving_piFinSuccAbove (fun _ : Fin (p+1) => ν) j).symm
  have one : Integrable (fun x : ℝ => x) ν := by
    have h2 := PositiveScalar.normal_second
    have sq : Integrable (fun x : ℝ => x^2) ν := by
      by_contra hn
      have := integral_undef hn
      change (∫ x:ℝ,x^2 ∂ν)=1 at h2
      linarith
    have hp := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr sq
    exact hp.integrable (by norm_num)
  have mf : ∀ r : Vec p, Measurable (fun x => Fx (j.insertNth x r)) := by
    intro r; exact hFx.comp ((e.symm.measurable).comp (measurable_id.prodMk measurable_const))
  change (∫ g, Fx g ∂Measure.pi (fun _ : Fin (p+1) => ν)) = ∫ g, g j*F g ∂Measure.pi (fun _ : Fin (p+1) => ν)
  rw [←hpres.integral_comp' Fx,←hpres.integral_comp' (fun g => g j*F g)]
  have md : Integrable (fun z : ℝ × Vec p => Fx (e.symm z)) (ν.prod (standardArray p)) := by
    exact (integrable_const bound'.choose).mono' (hFx.comp e.symm.measurable).aestronglyMeasurable (Eventually.of_forall (fun _ => bound'.choose_spec _))
  have mcoord : Integrable (fun z : ℝ × Vec p => z.1) (ν.prod (standardArray p)) := by
    simpa using one.mul_prod (integrable_const (μ:=standardArray p) (1:ℝ))
  have mm : Integrable (fun z : ℝ × Vec p => ((e.symm z) j)*F (e.symm z)) (ν.prod (standardArray p)) := by
    have h := mcoord.bdd_mul (hF.comp e.symm.measurable).aestronglyMeasurable
       (f:=fun z : ℝ×Vec p => F (e.symm z)) ⟨bound.choose,fun _ => bound.choose_spec _⟩
    simpa [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,mul_comm] using h
  change (∫ z : ℝ × Vec p, Fx (e.symm z) ∂ν.prod (standardArray p)) = ∫ z : ℝ × Vec p, (e.symm z) j*F (e.symm z) ∂ν.prod (standardArray p)
  rw [integral_prod_symm _ md,integral_prod_symm _ mm]
  apply integral_congr_ae; apply Eventually.of_forall; intro r
  have h := scalar_stein (fun y => F (j.insertNth y r)) (fun x => Fx (j.insertNth x r))
      (spatial r) (mf r) ⟨bound.choose,fun _ => bound.choose_spec _⟩ ⟨bound'.choose,fun _ => bound'.choose_spec _⟩
  simpa [e,ν,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv] using h

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open MeasureTheory ProbabilityTheory Specification PopulationAssembly Real Filter Finset
open scoped BigOperators Topology

private theorem boundInt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (bound : ∃ C, ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const bound.choose).mono' hf.aestronglyMeasurable (Eventually.of_forall bound.choose_spec)

/-- Integrate the heat supersolution along Gaussian interpolation in n=p+1
latent coordinates. The assumed pointwise chain derivatives and local domination
are explicit analytic regularity hypotheses. Differentiation under the integral,
all coordinate Gaussian integrations by parts, and the resulting inequality
are proved here. No expectation monotonicity or product inequality is assumed. -/
theorem interpolation_derivative_nonneg {p : ℕ} (F F' : ℝ → Vec (p+1) → ℝ)
    (L : Vec (p+1) → ℝ) (B C : Fin (p+1) → Vec (p+1) → ℝ) {σ t ε : ℝ}
    (hσ : 0<σ) (hε : 0<ε) (bound : Vec (p+1) → ℝ)
    (hF : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) (standardArray (p+1)))
    (intF : Integrable (F t) (standardArray (p+1))) (mF' : Measurable (F' t))
    (MB : ∀ g τ, τ ∈ Metric.ball t ε → ‖F' τ g‖ ≤ bound g)
    (MI : Integrable bound (standardArray (p+1)))
    (chain : ∀ g τ, τ ∈ Metric.ball t ε → HasDerivAt (fun θ => F θ g) (F' τ g) τ)
    (decompose : ∀ g, F' t g = L g - (1/(2*σ))*(∑ j,g j*B j g))
    (parabolic : ∀ g, 0 ≤ 2*L g - ∑ j, C j g)
    (grad : ∀ j (rest : Vec p) x, HasDerivAt (fun y => B j (j.insertNth y rest)) (σ*C j (j.insertNth x rest)) x)
    (mL : Measurable L) (bdL : ∃ M, ∀ g, ‖L g‖ ≤ M)
    (mB : ∀ j, Measurable (B j)) (bB : ∀ j, ∃ M, ∀ g, ‖B j g‖ ≤ M)
    (mC : ∀ j, Measurable (C j)) (bC : ∀ j, ∃ M, ∀ g, ‖C j g‖ ≤ M) :
    0 ≤ deriv (fun τ => ∫g,F τ g ∂standardArray (p+1)) t := by
  let μ := standardArray (p+1)
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) hε hF intF mF'.aestronglyMeasurable
       (Eventually.of_forall (fun g τ ht => MB g τ ht)) MI (Eventually.of_forall (fun g τ ht => chain g τ ht))
  have si (j : Fin (p+1)) : (∫g,g j*B j g ∂μ)=σ* ∫g,C j g ∂μ := by
    have h := coordinate_stein j (B j) (fun g => σ*C j g) (mB j) (measurable_const.mul (mC j)) (bB j)
       ⟨‖σ‖*(bC j).choose,fun g => by rw [norm_mul];exact mul_le_mul_of_nonneg_left ((bC j).choose_spec _) (norm_nonneg _)⟩ (grad j)
    rw [integral_const_mul] at h
    exact h.symm
  have rid : Integrable id (gaussianReal 0 1) := by
    have sq : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
      by_contra hn
      have eid := integral_undef hn
      linarith [PositiveScalar.normal_second]
    exact ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr sq).integrable (by norm_num)
  have gi (j : Fin (p+1)) : Integrable (fun g => g j*B j g) μ := by
    have gI : Integrable (fun g : Vec (p+1) => g j) μ :=
       ((PositiveScalar.eval_preserve (gaussianReal 0 1) j).integrable_comp measurable_id.aestronglyMeasurable).2 rid
    simpa only [mul_comm] using gI.bdd_mul (mB j).aestronglyMeasurable (bB j)
  have ci (j : Fin (p+1)) := boundInt μ (C j) (mC j) (bC j)
  have li := boundInt μ L mL bdL
  have normal : 0 ≤ ∫ g, 2*L g-∑j,C j g ∂μ := integral_nonneg parabolic
  rw [integral_sub (li.const_mul 2) (integrable_finset_sum (s:=univ) (fun j _ => ci j)),integral_const_mul,
      integral_finset_sum _ (fun j _ => ci j)] at normal
  rw [hdiff.2.deriv]
  simp_rw [decompose]
  rw [integral_sub li ((integrable_finset_sum (s:=univ) (fun j _ => gi j)).const_mul _),integral_const_mul,
       integral_finset_sum _ (fun j _ => gi j)]
  simp_rw [si]; rw [←mul_sum]
  have c : 1/(2*σ)*σ = 1/2 := by field_simp; ring
  rw [←mul_assoc,c];linarith

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification PopulationAssembly
open scoped BigOperators Topology

theorem profile_interval_bounds {u v a b t x : ℝ} (hab : a≤b) :
    min u (u+v) ≤ intervalProfile u v a b t x ∧ intervalProfile u v a b t x ≤ max u (u+v) := by
  have mono : Monotone gaussianCdf := fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  have ha : 0≤halfSpace a t x := ENNReal.toReal_nonneg
  have hb : halfSpace b t x ≤ 1 := measureReal_le_one
  have h := mono (div_le_div_of_nonneg_right (sub_le_sub_right hab x) (Real.sqrt_nonneg t))
  change halfSpace a t x ≤ halfSpace b t x at h
  dsimp [intervalProfile]
  by_cases hv : 0 ≤ v
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    constructor <;> nlinarith [mul_nonneg hv (sub_nonneg.mpr h),mul_nonneg hv (show 0≤1-(halfSpace b t x-halfSpace a t x) by linarith)]
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hv)) (sub_nonneg.mpr h),
            mul_nonneg (neg_nonneg.mpr (le_of_not_ge hv)) (show 0≤1-(halfSpace b t x-halfSpace a t x) by linarith)]

/-- The two values of each regularized binary interval test are sufficient to
ensure the positivity required by the logarithmic heat argument. -/
theorem genuine_positive_interval_supersolution {p : ℕ} (P : Experiments.RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (spec : spectralBounds P κ K)
    (factor : ∀ i j,(∑ l,A i l*A j l)=correl P i j)
    (u v a b z : Vec p) (t : ℝ) (ht : 0<t) (order : ∀j,a j≤b j)
    (out_pos : ∀j,0<u j) (in_pos : ∀j,0<u j+v j) :
    let ψ := fun i τ x => Real.log (intervalProfile (u i) (v i) (a i) (b i) τ x)/K
    0 ≤ 2*deriv (fun τ => product ψ τ z) t - ∑ l, deriv (deriv (fun y => product ψ t (line A l z y))) 0 :=
  gaussian_interval_heat_supersolution P A hK row spec factor u v a b z t ht
       (fun i x => (lt_min (out_pos i) (in_pos i)).trans_le (profile_interval_bounds (t:=t) (x:=x) (order i)).1)

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

/-- A joint time/position derivative for the normal half-space profile. -/
theorem halfspace_along (a t : ℝ) (ht : 0<t) (x : ℝ→ℝ) (v : ℝ) (hx : HasDerivAt x v t) :
    let h := halfspace_heat a t ht
    HasDerivAt (fun τ => halfSpace a τ (x τ)) (h.dt (x t)+h.dx (x t)*v) t := by
  dsimp only
  let y := (a-x t)/sqrt t
  have d := (hx.const_sub a).div (Real.hasDerivAt_sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne'
  convert (cdf_derivative y).comp t d using 1
  dsimp [halfspace_heat,y]
  have rp := Real.sqrt_pos.mpr ht
  generalize Real.sqrt t = r at rp ⊢
  field_simp [rp.ne'];ring

theorem interval_along (u v a b t : ℝ) (ht : 0<t) (x : ℝ→ℝ) (v₀ : ℝ) (hx : HasDerivAt x v₀ t) :
    let h := interval_heat u v a b t ht
    HasDerivAt (fun τ => intervalProfile u v a b τ (x τ)) (h.dt (x t)+h.dx (x t)*v₀) t := by
  have h := ((halfspace_along b t ht x v₀ hx).const_mul v).const_add u
  have k := h.add ((halfspace_along a t ht x v₀ hx).const_mul (-v))
  convert k using 1
  dsimp [interval_heat,ScalarHeat.lin,ScalarHeat.constant];ring

/-- Source-space first derivatives and the second derivatives along columns
of the actual Gaussian factor. -/
def gradForm {p} (ψ : Fin p → ℝ→ℝ→ℝ) (b : Fin p → ℝ→ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (z : Vec p) (l : Fin p) := product ψ t z*(∑j,b j (z j)*A j l)
def curvForm {p} (ψ : Fin p → ℝ→ℝ→ℝ) (b c : Fin p → ℝ→ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (z : Vec p) (l : Fin p) := product ψ t z*((∑j,b j (z j)*A j l)^2+∑j,c j (z j)*(A j l)^2)

def latent {p} (A : Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) (g : Vec p) : Vec p := fun j => σ*correlatedObservation A g j

private theorem latent_insert_der {p} (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (σ : ℝ)
    (l : Fin (p+1)) (r : Vec p) (x : ℝ) (j : Fin (p+1)) :
    HasDerivAt (fun y => latent A σ (l.insertNth y r) j) (σ*A j l) x := by
  have eqn : (fun y => latent A σ (l.insertNth y r) j) =
      fun y => σ*(A j l*y+∑ i,A j (l.succAbove i)*r i) := by
    funext y; unfold latent correlatedObservation
    rw [l.sum_univ_succAbove];simp
  rw [eqn]
  simpa using ((((hasDerivAt_id x).const_mul (A j l)).add_const (∑ i,A j (l.succAbove i)*r i)).const_mul σ)

/-- Changing one latent Gaussian coordinate differentiates the gradient form
into the corresponding spatial curvature times σ (the actual scalar noise scale). -/
theorem latent_gradient_der {p} (ψ : Fin (p+1) → ℝ→ℝ→ℝ) (b c : Fin (p+1) → ℝ→ℝ)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (σ t : ℝ) (l : Fin (p+1)) (r : Vec p) (x : ℝ)
    (hb : ∀j y,HasDerivAt (ψ j t) (b j y) y) (hc : ∀j y,HasDerivAt (b j) (c j y) y) :
    HasDerivAt (fun y => gradForm ψ b A t (latent A σ (l.insertNth y r)) l)
      (σ*curvForm ψ b c A t (latent A σ (l.insertNth x r)) l) x := by
  let z := fun y => latent A σ (l.insertNth y r)
  have h := fun j => (hb j _).comp x (latent_insert_der A σ l r x j)
  have u := (HasDerivAt.sum (u:=univ) (fun j _ => h j)).exp
  have v := HasDerivAt.sum (u:=univ) (fun j _ => (((hc j _).comp x (latent_insert_der A σ l r x j)).mul_const (A j l)))
  have d := u.mul v
  have sum1 : (∑j,b j (z x j)*(σ*A j l))=σ*∑j,b j (z x j)*A j l := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have sum2 : (∑j,c j (z x j)*(σ*A j l)*A j l)=σ*∑j,c j (z x j)*(A j l)^2 := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  convert d using 1
  dsimp only [curvForm,product]
  change _ = ((_*∑j,b j (z x j)*(σ*A j l))*_)+_*∑j,c j (z x j)*(σ*A j l)*A j l
  rw [sum1,sum2]; dsimp only [z,Function.comp_apply]; ring

/-- The joint chain rule for the moving latent Gaussian point. Its drift is
a sum of the *same* gradient forms as in `latent_gradient_der`. -/
theorem latent_time_der {p} (ψ : Fin p → ℝ→ℝ→ℝ) (b v : Fin p → ℝ→ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (σ : ℝ→ℝ) (s' t : ℝ) (g : Vec p) (hs : HasDerivAt σ s' t)
    (hd : ∀ j x ω, HasDerivAt x ω t → HasDerivAt (fun τ => ψ j τ (x τ)) (v j (x t)+b j (x t)*ω) t) :
    let z := latent A (σ t) g
    HasDerivAt (fun τ => product ψ τ (latent A (σ τ) g))
      (product ψ t z*(∑ j, v j (z j)) + s'*(∑ l,g l*gradForm ψ b A t z l)) t := by
  let z := latent A (σ t) g
  have hj (j : Fin p) := hd j (fun τ => latent A (σ τ) g j) (s'*correlatedObservation A g j)
      (hs.mul_const _)
  have h := (HasDerivAt.sum (u:=univ) (fun j _ => hj j)).exp
  convert h using 1
  dsimp only [gradForm]
  change _ = product ψ t z*(∑j,(v j (z j)+b j (z j)*(s'*correlatedObservation A g j)))
  rw [Finset.sum_add_distrib,mul_add]
  congr 1
  unfold correlatedObservation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun j l => product ψ t z * (b j (z j)*(s'*(A j l*g l))))]
  apply sum_congr rfl;intro l _; apply sum_congr rfl;intro j _; ring

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

private theorem cdf_lo : Tendsto gaussianCdf atBot (𝓝 0) := by
  have e : (cdf (gaussianReal 0 1) : ℝ → ℝ)=gaussianCdf := funext (fun x => cdf_eq_real _ _)
  exact e ▸ tendsto_cdf_atBot (gaussianReal 0 1)
private theorem cdf_hi : Tendsto gaussianCdf atTop (𝓝 1) := by
  have e : (cdf (gaussianReal 0 1) : ℝ → ℝ)=gaussianCdf := funext (fun x => cdf_eq_real _ _)
  exact e ▸ tendsto_cdf_atTop (gaussianReal 0 1)

private theorem halfspace_endpoint0 (a q : ℝ) (h : q≠a) (x : ℝ→ℝ) (hx : Tendsto x (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun τ => halfSpace a τ (x τ)) (𝓝[>] 0) (𝓝 (if q<a then 1 else 0)) := by
  have hs0 : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hs0, mem_of_superset self_mem_nhdsWithin (fun y (hy : y∈Set.Ioi (0:ℝ)) => Real.sqrt_pos.mpr hy)⟩
  have hd := tendsto_inv_nhdsGT_zero.comp hs
  have ha := (tendsto_const_nhds (x:=a)).sub hx
  by_cases side : q<a
  · rw [if_pos side]
    simpa [halfSpace,div_eq_mul_inv,Function.comp_def] using cdf_hi.comp (ha.pos_mul_atTop (sub_pos.mpr side) hd)
  · rw [if_neg side]
    have opp : a<q := lt_of_le_of_ne (le_of_not_gt side) h.symm
    simpa [halfSpace,div_eq_mul_inv,Function.comp_def] using cdf_lo.comp (ha.neg_mul_atTop (sub_neg.mpr opp) hd)

def intervalValue (u v a b x : ℝ) := if a<x ∧ x≤b then u+v else u

theorem interval_endpoint0 (u v a b q : ℝ) (hab : a≤b) (ha : q≠a) (hb : q≠b)
    (x : ℝ→ℝ) (hx : Tendsto x (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun τ => intervalProfile u v a b τ (x τ)) (𝓝[>] 0) (𝓝 (intervalValue u v a b q)) := by
  have h := ((tendsto_const_nhds (x:=u)).add ((tendsto_const_nhds (x:=v)).mul (halfspace_endpoint0 b q hb x hx))).add
    ((tendsto_const_nhds (x:=-v)).mul (halfspace_endpoint0 a q ha x hx))
  convert h using 2
  unfold intervalValue
  by_cases qa : q<a
  · have qb : q<b := qa.trans_le hab
    simp [qa,qb,not_lt_of_ge qa.le]
  · have aq : a<q := lt_of_le_of_ne (le_of_not_gt qa) ha.symm
    by_cases qb : q<b
    · simp [qa,qb,aq,qb.le]
    · have bq : b<q := lt_of_le_of_ne (le_of_not_gt qb) hb.symm
      simp [qa,qb,aq,not_le_of_gt bq]

private theorem interval_measurable (u v a b t : ℝ) : Measurable (intervalProfile u v a b t) := by
  have cdfM : Measurable gaussianCdf := (continuous_iff_continuousAt.mpr (fun x => (cdf_derivative x).continuousAt)).measurable
  unfold intervalProfile halfSpace
  fun_prop

private theorem corr_measurable {p} (A : Matrix (Fin p) (Fin p) ℝ) : Measurable (correlatedObservation A) := by
  unfold correlatedObservation;fun_prop

/-- Every actual Gaussian factor coordinate has its scalar N(0,1) law, hence
neither endpoint of a fixed interval has mass in the correlated vector. -/
theorem avoid_boundaries {p} (A : Matrix (Fin p) (Fin p) ℝ) (diag : ∀j,(A*A.transpose) j j=1) (a b : Vec p) :
    ∀ᵐ g ∂standardArray p, ∀j, correlatedObservation A g j≠a j ∧ correlatedObservation A g j≠b j := by
  classical
  apply ae_all_iff.mpr;intro j
  have h := ProjectedSandwich.factorLaw_marginal A diag j
  rw [ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j) (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at h
  change (standardArray p).map (fun g => correlatedObservation A g j)=gaussianReal 0 1 at h
  have m := (measurable_pi_apply j).comp (corr_measurable A)
  have hu (y : ℝ) : ∀ᵐ g ∂standardArray p,correlatedObservation A g j ≠ y := by
    have E : ∀ᵐ x ∂(standardArray p).map (fun g => correlatedObservation A g j), x ≠ y := by
      rw [h,ae_iff];simp
      exact gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero (measure_singleton y)
    exact (ae_map_iff (p:=fun x : ℝ=>x≠y) m.aemeasurable (measurableSet_singleton y).compl).mp E
  exact (hu (a j)).and (hu (b j))

/-- The actual Gaussian interpolation, in the multiplicative normalization. -/
def interpolation {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p) (t : ℝ) :=
  ∫ g, ∏j,(intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j))^(K⁻¹) ∂standardArray p

private theorem meas_interp_term {p} (A : Matrix (Fin p) (Fin p) ℝ) (K t : ℝ) (u v a b : Vec p) :
  Measurable (fun g => ∏j,(intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j))^(K⁻¹)) := by
  refine Finset.measurable_prod _ (fun j _ => ?_)
  have m : Measurable (fun g => intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j)) := (interval_measurable (u j) (v j) (a j) (b j) t).comp
             (measurable_const.mul ((measurable_pi_apply j).comp (corr_measurable A)))
  exact m.pow_const _

private theorem bound_interp_term {p} (A : Matrix (Fin p) (Fin p) ℝ) (K t : ℝ) (u v a b : Vec p)
    (hK : 0<K) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j) (g : Vec p) :
  ‖∏j,(intervalProfile (u j) (v j) (a j) (b j) t (latent A (sqrt (1-t)) g j))^(K⁻¹)‖ ≤
    ∏j,(max (u j) (u j+v j))^(K⁻¹) := by
  have pos (j : Fin p) := (lt_min (hu j) (hv j)).trans_le
      (profile_interval_bounds (t:=t) (x:=latent A (sqrt (1-t)) g j) (hO j)).1
  rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg (fun j _ => Real.rpow_nonneg (pos j).le _))]
  refine prod_le_prod (fun j _=>Real.rpow_nonneg (pos j).le _) (fun j _ => Real.rpow_le_rpow (pos j).le ?_ (inv_nonneg.mpr hK.le))
  exact (profile_interval_bounds (t:=t) (x:=latent A (sqrt (1-t)) g j) (hO j)).2

/-- Strong endpoint identification by dominated convergence under the actual
correlated Gaussian factor; boundary sets are discharged from the marginal law. -/
theorem interpolation_endpoint0 {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p)
    (hK : 0<K) (diag : ∀j,(A*A.transpose) j j=1) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j) :
    Tendsto (interpolation A K u v a b) (𝓝[>] 0)
      (𝓝 (∫g,∏j,(intervalValue (u j) (v j) (a j) (b j) (correlatedObservation A g j))^(K⁻¹) ∂standardArray p)) := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ∏j,(max (u j) (u j+v j))^(K⁻¹))
  · exact Eventually.of_forall (fun _=> (meas_interp_term A K _ u v a b).aestronglyMeasurable)
  · exact Eventually.of_forall (fun _ => Eventually.of_forall (bound_interp_term A K _ u v a b hK hO hu hv))
  · exact integrable_const _
  · filter_upwards [avoid_boundaries A diag a b] with g hg
    apply tendsto_finset_prod; intro j _
    have lim : Tendsto (fun t => latent A (sqrt (1-t)) g j) (𝓝[>] (0:ℝ)) (𝓝 (correlatedObservation A g j)) := by
      simpa [latent] using (((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0)))).sqrt.mul_const (correlatedObservation A g j))
    exact (interval_endpoint0 _ _ _ _ _ (hO j) (hg j).1 (hg j).2 _ lim).rpow_const (Or.inr (inv_nonneg.mpr hK.le))

/-- At the other endpoint the latent normal argument vanishes, giving the
product of scalar marginal expectations. -/
theorem interpolation_endpoint1 {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p)
    (hK : 0<K) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j) :
    Tendsto (interpolation A K u v a b) (𝓝 (1:ℝ))
      (𝓝 (∏j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹))) := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have cdfC : Continuous gaussianCdf := continuous_iff_continuousAt.mpr fun x => (cdf_derivative x).continuousAt
  have hc (d q : ℝ) : Tendsto (fun t => gaussianCdf ((d-sqrt (1-t)*q)/sqrt t)) (𝓝 (1:ℝ)) (𝓝 (gaussianCdf d)) := by
    have lim : ContinuousAt (fun t:ℝ=>(d-sqrt (1-t)*q)/sqrt t) 1 := by fun_prop (disch:=norm_num)
    simpa using cdfC.continuousAt.tendsto.comp lim.tendsto
  have e : (∫ _ : Vec p, ∏ j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹) ∂standardArray p)
      = ∏ j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹) := by simp
  rw [←e]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ∏j,(max (u j) (u j+v j))^(K⁻¹))
  · exact Eventually.of_forall (fun _=> (meas_interp_term A K _ u v a b).aestronglyMeasurable)
  · exact Eventually.of_forall (fun _ => Eventually.of_forall (bound_interp_term A K _ u v a b hK hO hu hv))
  · exact integrable_const _
  · apply Eventually.of_forall; intro g;apply tendsto_finset_prod;intro j _
    have hi := ((tendsto_const_nhds (x:=u j)).add ((tendsto_const_nhds (x:=v j)).mul (hc (b j) (correlatedObservation A g j)))).add
       ((tendsto_const_nhds (x:=-v j)).mul (hc (a j) (correlatedObservation A g j)))
    apply Tendsto.rpow_const _ (Or.inr (inv_nonneg.mpr hK.le))
    convert hi using 2; ring

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

/-- Conversion from monotonicity in the open time interval into Gaussian Hölder
for strictly positive binary coordinate tests, including both actual endpoints. -/
theorem binary_holder_of_monotone {p} (A : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) (u v a b : Vec p)
    (hK : 0<K) (diag : ∀j,(A*A.transpose) j j=1) (hO : ∀j,a j≤b j) (hu : ∀j,0<u j) (hv : ∀j,0<u j+v j)
    (mono : MonotoneOn (interpolation A K u v a b) (Set.Ioo 0 1)) :
    (∫g,∏j,(intervalValue (u j) (v j) (a j) (b j) (correlatedObservation A g j))^(K⁻¹) ∂standardArray p)
       ≤ ∏j,(u j+v j*(gaussianCdf (b j)-gaussianCdf (a j)))^(K⁻¹) := by
  have left := interpolation_endpoint0 A K u v a b hK diag hO hu hv
  have one : Tendsto (fun x : ℝ => 1-x) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0)))
  have right := (interpolation_endpoint1 A K u v a b hK hO hu hv).comp one
  apply le_of_tendsto_of_tendsto left right
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,ht] with x hx hx'
  change 0<x at hx
  change interpolation A K u v a b x ≤ interpolation A K u v a b (1-x)
  exact mono ⟨hx,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification PopulationAssembly
open scoped BigOperators Topology

/-- Existence of a finite absolute bound on the specified domain. Constants
here may depend on fixed p; their size disappears in Gaussian interpolation. -/
def bounded {T : Type*} (f : T → ℝ) := ∃ M : ℝ, 0≤M ∧ ∀ y, |f y|≤M
namespace bounded
variable {T : Type*} {f g : T → ℝ}

theorem const (a : ℝ) : bounded (fun _ : T => a) := ⟨|a|,abs_nonneg _,fun _=>le_rfl⟩
theorem add (hf : bounded f) (hg : bounded g) : bounded (fun y => f y+g y) := by
  obtain ⟨M,hM,h⟩ := hf;obtain ⟨N,hN,j⟩ := hg
  exact ⟨M+N,add_nonneg hM hN,fun y=>(abs_add_le _ _).trans (add_le_add (h y) (j y))⟩
theorem neg (hf : bounded f) : bounded (fun y=>-f y) := by simpa [bounded] using hf
theorem mul (hf : bounded f) (hg : bounded g) : bounded (fun y => f y*g y) := by
  obtain ⟨M,hM,h⟩ := hf;obtain ⟨N,hN,j⟩ := hg
  exact ⟨M*N,mul_nonneg hM hN,fun y=>by rw [abs_mul]; exact mul_le_mul (h y) (j y) (abs_nonneg _) hM⟩
theorem sq (hf : bounded f) : bounded (fun y=>f y^2) := by simpa only [pow_two] using hf.mul hf

theorem inv_of_lower {d : ℝ} (hd : 0<d) (h : ∀ y, d≤f y) : bounded (fun y => (f y)⁻¹) := by
  refine ⟨d⁻¹,inv_nonneg.mpr hd.le,fun y=>?_⟩
  rw [abs_of_nonneg (inv_nonneg.mpr (hd.le.trans (h y)))];exact inv_anti₀ hd (h y)

theorem log_of_lower {d : ℝ} (hd : 0<d) (h : ∀ y, d≤f y) (hf : bounded f) : bounded (fun y => Real.log (f y)) := by
  obtain ⟨M,_,ub⟩ := hf
  refine ⟨|Real.log d|+|Real.log M|,by positivity,fun y => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [Real.log_le_log hd (h y),neg_abs_le (Real.log d),abs_nonneg (Real.log M)]
  · linarith [Real.log_le_log (hd.trans_le (h y)) ((le_abs_self _).trans (ub y)),le_abs_self (Real.log M),abs_nonneg (Real.log d)]

theorem exp (hf : bounded f) : bounded (fun y=>Real.exp (f y)) := by
  obtain ⟨M,_,ub⟩:=hf
  exact ⟨Real.exp M,(Real.exp_pos _).le,fun y=>by rw [abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr ((le_abs_self _).trans (ub y))⟩
theorem sum {p : ℕ} (f : Fin p→T→ℝ) (h : ∀i,bounded (f i)) : bounded (fun y=>∑i,f i y) := by
  classical choose M hp hm using h
  exact ⟨∑i,M i,sum_nonneg (fun i _=>hp i),fun y=>(abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>hm i y))⟩
theorem comp {R : Type*} (hf : bounded f) (u : R→T) : bounded (fun y=>f (u y)) := by
  obtain ⟨M,hM,ub⟩:=hf; exact ⟨M,hM,fun y=>ub (u y)⟩
end bounded

def scalTheta (d t x : ℝ) := (d-x)/sqrt t
def dxSide (d t x : ℝ) := -density (scalTheta d t x)/sqrt t
def dxxSide (d t x : ℝ) := -(scalTheta d t x)*density (scalTheta d t x)/(sqrt t)^2
def dtSide (d t x : ℝ) := -(scalTheta d t x)*density (scalTheta d t x)/(2*(sqrt t)^2)
def dxInterval (v a b t x : ℝ) := v*dxSide b t x + (-v)*dxSide a t x
def dxxInterval (v a b t x : ℝ) := v*dxxSide b t x + (-v)*dxxSide a t x
def dtInterval (v a b t x : ℝ) := v*dtSide b t x + (-v)*dtSide a t x

def logI (K u v a b t x : ℝ) := Real.log (intervalProfile u v a b t x)/K
def bI (K u v a b t x : ℝ) := dxInterval v a b t x / intervalProfile u v a b t x /K
def cI (K u v a b t x : ℝ) :=
  ((dxxInterval v a b t x*intervalProfile u v a b t x-(dxInterval v a b t x)^2)/(intervalProfile u v a b t x)^2)/K
def vI (K u v a b t x : ℝ) := dtInterval v a b t x / intervalProfile u v a b t x/K

private theorem density_bounds : bounded density ∧ bounded (fun x=>x*density x) := by
  let c := (sqrt (2*Real.pi))⁻¹
  have cp : 0≤c := by dsimp [c];positivity
  have rn (x : ℝ) : 0≤density x := gaussianPDFReal_nonneg ..
  have b1 (x : ℝ) : density x ≤ c := by rw [density_closed]; apply mul_le_of_le_one_right cp; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  refine ⟨⟨c,cp,fun x=>by rw [abs_of_nonneg (rn x)];exact b1 x⟩,⟨c,cp,fun x=>?_⟩⟩
  have xx : |x| ≤ Real.exp (x^2/2) := by
    have w := Real.add_one_le_exp (x^2/2)
    have z := sq_nonneg (|x|-1); rw [sub_sq,sq_abs] at z; linarith
  rw [abs_mul,abs_of_nonneg (rn x),density_closed]
  have h := mul_le_mul_of_nonneg_right xx (by positivity : 0≤c*Real.exp (-(x^2)/2))
  calc _ ≤ Real.exp (x^2/2)*(c*Real.exp (-(x^2)/2)) := h
       _ = c := by rw [mul_left_comm,←Real.exp_add,show x^2/2+ -(x^2)/2=0 by ring,Real.exp_zero,mul_one]

/-- Exact scalar log-heat profiles and their first spatial, second spatial
and time derivatives are uniformly bounded on every positive-time strip,
uniformly over the moving scalar observation x. -/
theorem profile_strip_bounds {T : Type*} (t x : T→ℝ) {d K u v a b : ℝ} (hd : 0<d)
    (strip : ∀y,d≤t y) (order : a≤b) (out_pos : 0<u) (in_pos : 0<u+v) :
    bounded (fun y=>logI K u v a b (t y) (x y)) ∧ bounded (fun y=>bI K u v a b (t y) (x y)) ∧
    bounded (fun y=>cI K u v a b (t y) (x y)) ∧ bounded (fun y=>vI K u v a b (t y) (x y)) := by
  let P := fun y=>intervalProfile u v a b (t y) (x y)
  have hlow (y) : min u (u+v)≤P y := (profile_interval_bounds order).1
  have hpos := lt_min out_pos in_pos
  have ph : bounded P := by
    refine ⟨max u (u+v),out_pos.le.trans (le_max_left ..),fun y=>?_⟩
    rw [abs_of_nonneg (hpos.le.trans (hlow y))];exact (profile_interval_bounds order).2
  have Rp : bounded (fun y=>(sqrt (t y))⁻¹) := bounded.inv_of_lower (sqrt_pos.mpr hd) (fun y=>Real.sqrt_le_sqrt (strip y))
  have den := fun a=>density_bounds.1.comp (fun y=>scalTheta a (t y) (x y))
  have sc := fun a=>density_bounds.2.comp (fun y=>scalTheta a (t y) (x y))
  have Dx (a) : bounded (fun y=>dxSide a (t y) (x y)) := by simpa [dxSide,div_eq_mul_inv] using (den a).neg.mul Rp
  have Dxx (a) : bounded (fun y=>dxxSide a (t y) (x y)) := by simpa only [dxxSide,div_eq_mul_inv,inv_pow,neg_mul] using (sc a).neg.mul Rp.sq
  have Dt (a) : bounded (fun y=>dtSide a (t y) (x y)) := by
    convert ((sc a).neg.mul Rp.sq).mul (bounded.const (2:ℝ)⁻¹) using 1
    funext y; unfold dtSide;ring
  have comb (f : ℝ→ℝ→ℝ→ℝ) (hf : ∀d,bounded (fun y=>f d (t y) (x y))) :=
       ((bounded.const v).mul (hf b)).add ((bounded.const (-v)).mul (hf a))
  have bx := (comb _ Dx); have bxx := (comb _ Dxx); have bt := (comb _ Dt)
  have Pi := bounded.inv_of_lower hpos hlow
  have ki := bounded.const (T:=T) K⁻¹
  refine ⟨?_,?_,?_,?_⟩
  · exact (ph.log_of_lower hpos hlow).mul ki
  · exact (bx.mul Pi).mul ki
  · simpa only [cI,div_eq_mul_inv,inv_pow,sub_eq_add_neg,dxInterval,dxxInterval,P] using
        ((((bxx.mul ph).add bx.sq.neg).mul Pi.sq).mul ki)
  · exact (bt.mul Pi).mul ki

end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

structure BinaryIntervals (p : ℕ) where
  A : Matrix (Fin p) (Fin p) ℝ
  K : ℝ
  u : Vec p
  v : Vec p
  lo : Vec p
  hi : Vec p
  kpos : 0<K
  order : ∀ j,lo j≤hi j
  outPos : ∀ j,0<u j
  inPos : ∀ j,0<u j+v j

namespace BinaryIntervals
variable {p : ℕ} (d : BinaryIntervals p)
def phi (j : Fin p) := logI d.K (d.u j) (d.v j) (d.lo j) (d.hi j)
def first (t : ℝ) (j : Fin p) := bI d.K (d.u j) (d.v j) (d.lo j) (d.hi j) t
def second (t : ℝ) (j : Fin p) := cI d.K (d.u j) (d.v j) (d.lo j) (d.hi j) t
def vel (t : ℝ) (j : Fin p) := vI d.K (d.u j) (d.v j) (d.lo j) (d.hi j) t

def pos (j : Fin p) (t x : ℝ) : 0 < intervalProfile (d.u j) (d.v j) (d.lo j) (d.hi j) t x :=
  (lt_min (d.outPos _) (d.inPos _)).trans_le (profile_interval_bounds (d.order _)).1

private theorem jet (t : ℝ) (ht : 0<t) (j : Fin p) (x : ℝ) :
    let H:=interval_heat (d.u j) (d.v j) (d.lo j) (d.hi j) t ht
    H.dx x=dxInterval (d.v j) (d.lo j) (d.hi j) t x ∧
    H.dxx x=dxxInterval (d.v j) (d.lo j) (d.hi j) t x ∧
    H.dt x=dtInterval (d.v j) (d.lo j) (d.hi j) t x := by
  simp [interval_heat,ScalarHeat.lin,ScalarHeat.constant,halfspace_heat,dxInterval,dxxInterval,dtInterval,dxSide,dxxSide,dtSide,scalTheta]

theorem scalardata (t : ℝ) (ht : 0<t) (j : Fin p) :
    (∀x, HasDerivAt (fun τ=>d.phi j τ x) (d.vel t j x) t) ∧
    (∀x, HasDerivAt (d.phi j t) (d.first t j x) x) ∧
    (∀x, HasDerivAt (d.first t j) (d.second t j x) x) ∧
    (∀x, 2*d.vel t j x=d.second t j x+d.K*(d.first t j x)^2) := by
  have H := log_heat d.kpos (interval_heat (d.u j) (d.v j) (d.lo j) (d.hi j) t ht) (d.pos j t)
  simpa only [phi,first,second,vel,logI,bI,cI,vI,(d.jet t ht j _).1,(d.jet t ht j _).2.1,(d.jet t ht j _).2.2] using H

theorem scalarcurve (t : ℝ) (ht : 0<t) (j : Fin p) (x : ℝ→ℝ) (β : ℝ) (hx : HasDerivAt x β t) :
    HasDerivAt (fun τ=>d.phi j τ (x τ)) (d.vel t j (x t)+d.first t j (x t)*β) t := by
  have H := ((interval_along (d.u j) (d.v j) (d.lo j) (d.hi j) t ht x β hx).log (d.pos j t (x t)).ne').div_const d.K
  convert H using 1
  simp only [vel,first,vI,bI,(d.jet t ht j _).1,(d.jet t ht j _).2.2];ring

def scale (t : ℝ) := sqrt (1-t)
def z (t : ℝ) (g : Vec p) := latent d.A (scale t) g
def value (t : ℝ) (g : Vec p) := product d.phi t (d.z t g)
def grad (j : Fin p) (t : ℝ) (g : Vec p) := gradForm d.phi (d.first t) d.A t (d.z t g) j
def curv (j : Fin p) (t : ℝ) (g : Vec p) := curvForm d.phi (d.first t) (d.second t) d.A t (d.z t g) j
def time (t : ℝ) (g : Vec p) := d.value t g*(∑j,d.vel t j (d.z t g j))
def change (t : ℝ) (g : Vec p) := d.time t g - (1/(2*scale t))*(∑j,g j*d.grad j t g)

theorem value_eq (t : ℝ) (g : Vec p) :
    d.value t g = ∏j,(intervalProfile (d.u j) (d.v j) (d.lo j) (d.hi j) t (d.z t g j))^(d.K⁻¹) := by
  unfold value product
  rw [Real.exp_sum];apply prod_congr rfl;intro j _
  rw [Real.rpow_def_of_pos (d.pos j t _)]; rfl

theorem velocity (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (g : Vec p) : HasDerivAt (fun τ => d.value τ g) (d.change t g) t := by
  have sc : HasDerivAt scale (-(1/(2*scale t))) t := by
    convert (((hasDerivAt_id t).const_sub 1).sqrt (by dsimp;linarith [ht.2])) using 1
    dsimp [scale];ring
  have H := latent_time_der d.phi (d.first t) (d.vel t) d.A scale _ t g sc (d.scalarcurve t ht.1)
  convert H using 1
  dsimp [change,time,value,grad,z];ring

theorem meas_fields (t : ℝ) : Measurable (d.value t) ∧ Measurable (d.time t) ∧
    (∀j,Measurable (d.grad j t)) ∧ (∀j,Measurable (d.curv j t)) ∧ Measurable (d.change t) := by
  have mc : Measurable gaussianCdf := (continuous_iff_continuousAt.mpr (fun x => (cdf_derivative x).continuousAt)).measurable
  have md : Measurable density := (continuous_iff_continuousAt.mpr (fun x => (density_derivative x).continuousAt)).measurable
  have sources (j : Fin p) : Measurable (fun g => d.z t g j) := by unfold z latent correlatedObservation;fun_prop
  have scalar (j : Fin p) : Measurable (d.phi j t) ∧ Measurable (d.vel t j) ∧ Measurable (d.first t j) ∧ Measurable (d.second t j) := by
    refine ⟨?_,?_,?_,?_⟩
    · unfold phi logI intervalProfile halfSpace;fun_prop
    · unfold vel vI dtInterval dtSide scalTheta intervalProfile halfSpace;fun_prop
    · unfold first bI dxInterval dxSide scalTheta intervalProfile halfSpace;fun_prop
    · unfold second cI dxInterval dxxInterval dxSide dxxSide scalTheta intervalProfile halfSpace;fun_prop
  have f (j) := (scalar j).1.comp (sources j)
  have v (j) := (scalar j).2.1.comp (sources j)
  have b (j) := (scalar j).2.2.1.comp (sources j)
  have c (j) := (scalar j).2.2.2.comp (sources j)
  have val : Measurable (d.value t) := by unfold value product;fun_prop
  have tm : Measurable (d.time t) := by unfold time;fun_prop
  have gr (j) : Measurable (d.grad j t) := by unfold grad gradForm;change Measurable (fun g => d.value t g*_);fun_prop
  have cv (j) : Measurable (d.curv j t) := by unfold curv curvForm;change Measurable (fun g => d.value t g*_);fun_prop
  exact ⟨val,tm,gr,cv,by unfold change;fun_prop⟩
end BinaryIntervals
end WildCountSupport.GaussianHolderHeat

end

section

namespace WildCountSupport.GaussianHolderHeat.BinaryIntervals
open Real Finset Filter MeasureTheory ProbabilityTheory Specification Experiments PopulationAssembly
open scoped BigOperators Topology
variable {p : ℕ} (d : BinaryIntervals p)

/-- Finite-dimensional strip bounds for the full product and its time and
spatial derivatives. No dimension factor carries into the final comparison. -/
theorem strip_bounds {T : Type*} (t : T→ℝ) (g : T→Vec p) {cut : ℝ} (hc : 0<cut) (bound : ∀ y,cut≤t y) :
    bounded (fun y=>d.value (t y) (g y)) ∧ bounded (fun y=>d.time (t y) (g y)) ∧
    (∀j,bounded (fun y=>d.grad j (t y) (g y))) ∧ (∀j,bounded (fun y=>d.curv j (t y) (g y))) := by
  let z := fun y j => d.z (t y) (g y) j
  have s (j : Fin p) := profile_strip_bounds t (fun y=>z y j) (K:=d.K) hc bound (d.order j) (d.outPos j) (d.inPos j)
  have f (j) := (s j).1
  have b (j) := (s j).2.1
  have c (j) := (s j).2.2.1
  have v (j) := (s j).2.2.2
  have valueBound : bounded (fun y=>d.value (t y) (g y)) := (bounded.sum _ f).exp
  have grads (l) := bounded.sum _ (fun j => (b j).mul (bounded.const (d.A j l)))
  have curvs (l) := bounded.sum _ (fun j => (c j).mul (bounded.const ((d.A j l)^2)))
  exact ⟨valueBound,valueBound.mul (bounded.sum _ v),fun l => valueBound.mul (grads l),
     fun l=>valueBound.mul ((grads l).sq.add (curvs l))⟩

/-- The sign needed after Gaussian integration by parts, now for the explicit
profile fields evaluated at the actual scaled observation A g. -/
theorem parabolic (P : RowLaw p) {κ : ℝ} (row : standardRows P) (sp : spectralBounds P κ d.K)
    (fac : ∀i j,(∑ l,d.A i l*d.A j l)=correl P i j) {t : ℝ} (ht : 0<t) (g : Vec p) :
    0 ≤ 2*d.time t g - ∑ j,d.curv j t g := by
  let z := d.z t g
  have hj := d.scalardata t ht
  have h := product_heat_supersolution P d.A row sp fac d.phi t z (d.first t)
      (fun j=>d.second t j (z j)) (fun j=>d.vel t j (z j)) (fun j=>(hj j).1 _) (fun j=>(hj j).2.1)
      (fun j=>(hj j).2.2.1 _) (fun j=>(hj j).2.2.2 _)
  have tm := (HasDerivAt.sum (u:=univ) (fun j _ => (hj j).1 (z j))).exp.deriv
  change deriv (fun u=>product d.phi u z) t = d.time t g at tm
  rw [tm] at h
  simp_rw [column_curvature d.A _ z d.phi t (d.first t) (fun j=>d.second t j (z j))
     (fun j=>(hj j).2.1) (fun j=>(hj j).2.2.1 _)] at h
  exact h

private theorem gaussian_coord_abs (p : ℕ) (j : Fin p) : Integrable (fun g : Vec p => |g j|) (standardArray p) := by
  have sq : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
    by_contra hn; have eid := integral_undef hn;linarith [PositiveScalar.normal_second]
  have rid := ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr sq).integrable (by norm_num : (1:ENNReal)≤2)
  have gI : Integrable (fun g : Vec p => g j) (standardArray p) :=
       ((PositiveScalar.eval_preserve (gaussianReal 0 1) j).integrable_comp measurable_id.aestronglyMeasurable).2 rid
  exact gI.abs

/-- Locally in 0<t<1 the differentiated interpolation has an explicit
integrable envelope of the form M₀+∑Mⱼ|gⱼ|, from the preceding strip bounds. -/
theorem local_domination (t : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0<ε ∧ (∀τ∈Metric.ball t ε,τ∈Set.Ioo (0:ℝ) 1) ∧
    ∃ env : Vec p→ℝ, Integrable env (standardArray p) ∧
         ∀g τ,τ∈Metric.ball t ε → ‖d.change τ g‖ ≤ env g := by
  let ε := min t (1-t)/2
  have hε : 0<ε := by dsimp [ε];exact div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) (by norm_num)
  have bounds {τ} (h : τ∈Metric.ball t ε) : t/2≤τ ∧ τ≤(1+t)/2 := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    dsimp [ε] at h
    constructor <;> linarith [min_le_left t (1-t),min_le_right t (1-t)]
  refine ⟨ε,hε,(fun τ h=> ⟨by linarith [(bounds h).1,ht.1],by linarith [(bounds h).2,ht.2]⟩),?_⟩
  let E := Metric.ball t ε
  let T := E × Vec p
  let τ := fun y : T => y.1.val
  let g := fun y : T => y.2
  have B := d.strip_bounds τ g (cut:=t/2) (by linarith [ht.1]) (fun y=>(bounds y.1.property).1)
  have ss : bounded (fun y : T => (2*scale (τ y))⁻¹) := by
    apply bounded.inv_of_lower (d:=2*sqrt ((1-t)/2)) (mul_pos (by norm_num) (sqrt_pos.mpr (by linarith [ht.2])))
    intro y;apply mul_le_mul_of_nonneg_left _ (by norm_num);apply sqrt_le_sqrt; linarith [(bounds y.1.property).2]
  obtain ⟨M,M0,hM⟩:=B.2.1
  have gbd (j) := ss.mul (B.2.2.1 j)
  classical choose V V0 hV using gbd
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  refine ⟨fun x=>M+∑j,|x j| * V j,(integrable_const _).add (integrable_finset_sum (s:=univ) (fun j _ => (gaussian_coord_abs p j).mul_const (V j))),?_⟩
  intro x r hr
  let y : T := (⟨r,hr⟩,x)
  have eq : 1/(2*scale r)*(∑ j,x j*d.grad j r x)=∑ j,x j*((2*scale r)⁻¹*d.grad j r x) := by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  unfold change
  rw [Real.norm_eq_abs,eq]
  refine (abs_sub _ _).trans (add_le_add (hM y) ((abs_sum_le_sum_abs _ _).trans ?_))
  exact sum_le_sum (fun j _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hV j y) (abs_nonneg _))

end WildCountSupport.GaussianHolderHeat.BinaryIntervals

end

section

namespace WildCountSupport.GaussianHolderHeat.BinaryIntervals
open Real Finset Filter MeasureTheory ProbabilityTheory Specification Experiments PopulationAssembly
open scoped BigOperators Topology

/-- Gaussian interpolation monotonicity with all derivative and domination
hypotheses discharged for the actual positively regularized binary profiles. -/
theorem interpolation_monotone {p : ℕ} (d : BinaryIntervals (p+1)) (P : RowLaw (p+1))
    {κ : ℝ} (row : standardRows P) (sp : spectralBounds P κ d.K)
    (fac : ∀i j,(∑ l,d.A i l*d.A j l)=correl P i j) :
    MonotoneOn (interpolation d.A d.K d.u d.v d.lo d.hi) (Set.Ioo 0 1) := by
  let μ := standardArray (p+1)
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have e : interpolation d.A d.K d.u d.v d.lo d.hi = (fun t=>∫g,d.value t g ∂μ) := by
    funext t; exact integral_congr_ae (Eventually.of_forall (fun g=>(d.value_eq t g).symm))
  rw [e]
  have r (t : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) :
      DifferentiableAt ℝ (fun τ=>∫g,d.value τ g ∂μ) t ∧ 0≤deriv (fun τ=>∫g,d.value τ g ∂μ) t := by
    obtain ⟨ε,hε,sub,env,ie,bd⟩:=d.local_domination t ht
    have m := d.meas_fields t
    have f := d.strip_bounds (fun _ : Vec (p+1)=>t) id (cut:=t) ht.1 (fun _=>le_rfl)
    have fI : Integrable (d.value t) μ := (integrable_const f.1.choose).mono' m.1.aestronglyMeasurable (Eventually.of_forall f.1.choose_spec.2)
    have dr : ∀g τ, τ∈Metric.ball t ε → HasDerivAt (fun θ=>d.value θ g) (d.change τ g) τ :=
      fun g τ hτ => d.velocity τ (sub τ hτ) g
    have am : ∀ᶠ τ in 𝓝 t,AEStronglyMeasurable (d.value τ) μ := Eventually.of_forall (fun τ=>(d.meas_fields τ).1.aestronglyMeasurable)
    constructor
    · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) hε am fI m.2.2.2.2.aestronglyMeasurable
       (Eventually.of_forall (fun g τ ht=>bd g τ ht)) ie (Eventually.of_forall (fun g τ ht=>dr g τ ht))).2.differentiableAt
    · have gs (j : Fin (p+1)) (r : Vec p) (x : ℝ) := latent_gradient_der d.phi (d.first t) (d.second t) d.A
       (scale t) t j r x (fun j=>(d.scalardata t ht.1 j).2.1) (fun j=>(d.scalardata t ht.1 j).2.2.1)
      exact interpolation_derivative_nonneg d.value d.change (d.time t) (fun j=>d.grad j t) (fun j=>d.curv j t)
        (σ:=scale t) (t:=t) (sqrt_pos.mpr (sub_pos.mpr ht.2)) hε env am fI m.2.2.2.2 bd ie dr (fun _=>rfl)
        (d.parabolic P row sp fac ht.1) gs m.2.1 ⟨_,f.2.1.choose_spec.2⟩ m.2.2.1
        (fun j=>⟨_,(f.2.2.1 j).choose_spec.2⟩) m.2.2.2.1 (fun j=>⟨_,(f.2.2.2 j).choose_spec.2⟩)
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t ht=>(r t ht).1.continuousAt.continuousWithinAt)
  · intro t ht;exact (r t (interior_subset ht)).1.differentiableWithinAt
  · intro t ht;exact (r t (interior_subset ht)).2

/-- Gaussian generalized Hölder for all strictly positive binary coordinate
tests of bounded intervals, with arbitrary correlation under R ≤ K I. -/
theorem positive_binary_holder {p : ℕ} (d : BinaryIntervals (p+1)) (P : RowLaw (p+1))
    {κ : ℝ} (row : standardRows P) (sp : spectralBounds P κ d.K)
    (fac : ∀i j,(∑ l,d.A i l*d.A j l)=correl P i j) :
    (∫g,∏j,(intervalValue (d.u j) (d.v j) (d.lo j) (d.hi j) (correlatedObservation d.A g j))^(d.K⁻¹) ∂standardArray (p+1))
       ≤ ∏j,(d.u j+d.v j*(ScalarEdgeworth.gaussianCdf (d.hi j)-ScalarEdgeworth.gaussianCdf (d.lo j)))^(d.K⁻¹) := by
  have diag (i) : (d.A*d.A.transpose) i i=1 := by simpa [Matrix.mul_apply] using (fac i i).trans (row i).2
  exact binary_holder_of_monotone _ _ _ _ _ _ d.kpos diag d.order d.outPos d.inPos (d.interpolation_monotone P row sp fac)

end WildCountSupport.GaussianHolderHeat.BinaryIntervals

end

section

namespace WildCountSupport.GaussianCountClosure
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
    have hit : j∈N g ↔ ¬(a j<correlatedObservation A g j ∧ correlatedObservation A g j≤b j) := by simp only [N,I,violations,exitPattern,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_compl_iff,Set.mem_Ioc]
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

end WildCountSupport.GaussianCountClosure

end

section

namespace WildCountSupport.GaussianCountClosure
open Filter Finset MeasureTheory ProbabilityTheory Real RectangleSieve ProjectionSummation
open Specification Experiments PopulationAssembly ScalarEdgeworth GaussianHolderHeat
open scoped BigOperators Topology

/-- Any bounded interval agrees with the corresponding half-open interval away
from its endpoints. This includes empty sets, singletons and all endpoint conventions. -/
private theorem interval_endpoints (I : Set ℝ) (conn : I.OrdConnected) (lo : BddBelow I) (up : BddAbove I) :
    ∃ a b : ℝ, a≤b ∧ ∀ x, x≠a → x≠b → (x∈I ↔ x∈Set.Ioc a b) := by
  by_cases empty : I.Nonempty
  · refine ⟨sInf I,sSup I,csInf_le_csSup lo up empty,?_⟩
    intro x hx hy
    constructor
    · intro hi; exact ⟨lt_of_le_of_ne (csInf_le lo hi) hx.symm,le_csSup up hi⟩
    · intro hi
      obtain ⟨a,ha,hax⟩:=exists_lt_of_csInf_lt empty hi.1
      obtain ⟨b,hb,hxb⟩:=exists_lt_of_lt_csSup empty (lt_of_le_of_ne hi.2 hy)
      exact conn.out ha hb ⟨hax.le,hxb.le⟩
  · rw [Set.not_nonempty_iff_eq_empty] at empty
    exact ⟨0,0,le_rfl,by simp [empty]⟩

/-- The two coordinate-pattern laws coincide across arbitrary choices of finite
endpoint conventions under the actual correlated Gaussian factor. -/
theorem weight_of_endpoint_agreement {p} (A : Matrix (Fin p) (Fin p) ℝ) (diag : ∀j,(A*A.transpose) j j=1)
    (I : Fin p→Set ℝ) (a b : Vec p)
    (eq : ∀ j x, x≠a j → x≠b j → (x∈I j ↔ x∈Set.Ioc (a j) (b j))) :
    gaussianWeight A I=gaussianWeight A (fun j=>Set.Ioc (a j) (b j)) := by
  funext T
  apply measureReal_congr
  filter_upwards [avoid_boundaries A diag a b] with g h
  have e : violations I (correlatedObservation A g)=violations (fun j=>Set.Ioc (a j) (b j)) (correlatedObservation A g) := by
    ext j
    simp only [violations,exitPattern,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_compl_iff]
    exact not_congr (eq j _ (h j).1 (h j).2)
  exact congrArg (fun X => X=T) e

theorem countHolder_bounded_intervals {p : ℕ} (P : RowLaw (p+1)) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (sp : spectralBounds P κ K)
    (fac : ∀i j,(∑ l,A i l*A j l)=correl P i j) (I : Fin (p+1)→Set ℝ)
    (ord : ∀j,(I j).OrdConnected) (lo : ∀j,BddBelow (I j)) (up : ∀j,BddAbove (I j)) :
    let G:=gaussianWeight A I
    CountHolder G (fun j=>intersection G {j}) K := by
  classical choose a b h ab using fun j => interval_endpoints (I j) (ord j) (lo j) (up j)
  have diag (i) : (A*A.transpose) i i=1 := by simpa [Matrix.mul_apply] using (fac i i).trans (row i).2
  change CountHolder (gaussianWeight A I) (fun j=>intersection (gaussianWeight A I) {j}) K
  rw [weight_of_endpoint_agreement A diag I a b ab]
  exact countHolder_Ioc P A hK row sp fac a b h

/-- Intersect each interval with the cube of radius m. -/
def clip {p} (I : Fin p→Set ℝ) (m : ℕ) := fun j=>I j∩Set.Icc (-(m:ℝ)) (m:ℝ)

private theorem clip_pattern_eventually {p} (I:Fin p→Set ℝ) (x : Vec p) :
    ∀ᶠ m : ℕ in atTop, violations (clip I m) x=violations I x := by
  classical
  have e (j : Fin p) : ∀ᶠ m:ℕ in atTop, |x j|≤(m:ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop |x j|)
  filter_upwards [eventually_all.mpr e] with m hm
  ext j
  simp only [clip,violations,exitPattern,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_compl_iff,
            Set.mem_inter_iff,Set.mem_Icc]
  simp [le_trans (neg_le_neg (hm j)) (neg_abs_le _),le_trans (le_abs_self _) (hm j)]

/-- Actual Gaussian exact-pattern probabilities converge under cube truncation.
No rate and no independence of the factor coordinates is required. -/
theorem clip_weight_limit {p} (A : Matrix (Fin p) (Fin p) ℝ) (I : Fin p→Set ℝ)
    (hI : ∀j,MeasurableSet (I j)) (T : Finset (Fin p)) :
    Tendsto (fun m : ℕ=>gaussianWeight A (clip I m) T) atTop (𝓝 (gaussianWeight A I T)) := by
  let μ:=standardArray p
  letI : IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let f := fun (H : Fin p→Set ℝ) => (fun g=>violations H (correlatedObservation A g)) ⁻¹' {T}
  have corr : Measurable (correlatedObservation A) := by unfold correlatedObservation;fun_prop
  have ms (H : Fin p→Set ℝ) (h:∀j,MeasurableSet (H j)) : MeasurableSet (f H) :=
    (measurable_pattern H h T).preimage corr
  have hclip (m : ℕ) (j : Fin p) : MeasurableSet (clip I m j) := (hI j).inter measurableSet_Icc
  have mg (H : Fin p→Set ℝ) (h:∀j,MeasurableSet (H j)) : gaussianWeight A H T = ∫x, (f H).indicator (fun _=>(1:ℝ)) x ∂μ := by
    rw [integral_indicator_const _ (ms H h),smul_eq_mul,mul_one];rfl
  simp_rw [mg _ (hclip _),mg _ hI]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=> (1:ℝ))
  · exact Eventually.of_forall (fun m=>(measurable_const.indicator (ms _ (hclip m))).aestronglyMeasurable)
  · apply Eventually.of_forall; intro m; apply Eventually.of_forall; intro x
    by_cases hx : x∈f (clip I m) <;> simp [hx]
  · exact integrable_const _
  · apply Eventually.of_forall;intro x
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [clip_pattern_eventually I (correlatedObservation A x)] with m hm
    have hmem : x∈f (clip I m) ↔ x∈f I := by
      change (violations (clip I m) (correlatedObservation A x)=T) ↔ (violations I (correlatedObservation A x)=T);rw [hm]
    by_cases h0 : x∈f I
    · rw [Set.indicator_of_mem h0,Set.indicator_of_mem (hmem.mpr h0)]
    · rw [Set.indicator_of_not_mem h0,Set.indicator_of_not_mem (fun h=>h0 (hmem.mp h))]

/-- Genuine Gaussian product inequalities for arbitrary hyper-rectangle
coordinates, with no boundedness or endpoint convention restriction. -/
theorem countHolder_intervals {p : ℕ} (P : RowLaw (p+1)) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (sp : spectralBounds P κ K)
    (fac : ∀i j,(∑ l,A i l*A j l)=correl P i j) (I : Fin (p+1)→Set ℝ)
    (ord : ∀j,(I j).OrdConnected) (hI : ∀j,MeasurableSet (I j)) :
    let G:=gaussianWeight A I
    CountHolder G (fun j=>intersection G {j}) K := by
  classical
  let W := gaussianWeight A I
  let Ws := fun m=>gaussianWeight A (clip I m)
  have h (m : ℕ) : CountHolder (Ws m) (fun j=>intersection (Ws m) {j}) K :=
    countHolder_bounded_intervals P A hK row sp fac (clip I m)
      (fun j=>by letI := ord j;unfold clip;infer_instance)
      (fun j=> bddBelow_Icc.mono Set.inter_subset_right) (fun j=> bddAbove_Icc.mono Set.inter_subset_right)
  have lim (T) : Tendsto (fun m=>Ws m T) atTop (𝓝 (W T)) := clip_weight_limit A I hI T
  have ints (j : Fin (p+1)) : Tendsto (fun m=>intersection (Ws m) {j}) atTop (𝓝 (intersection W {j})) :=
    tendsto_finset_sum _ (fun T _=>(lim T).mul_const _)
  have gen (z : ℝ) : Tendsto (fun m=>countMoment (Ws m) z) atTop (𝓝 (countMoment W z)) :=
    tendsto_finset_sum _ (fun T _=>(lim T).mul_const _)
  constructor
  · apply le_of_tendsto_of_tendsto (lim ∅) _ (Eventually.of_forall (fun m=>(h m).zeroCount))
    exact tendsto_finset_prod _ (fun j _=>(tendsto_const_nhds.sub (ints j)).rpow_const (Or.inr (inv_nonneg.mpr hK.le)))
  · intro z hz
    apply le_of_tendsto_of_tendsto (gen z) _ (Eventually.of_forall (fun m=>(h m).transform z hz))
    exact tendsto_finset_prod _ (fun j _=>(tendsto_const_nhds.add (tendsto_const_nhds.mul (ints j))).rpow_const (Or.inr (inv_nonneg.mpr hK.le)))

end WildCountSupport.GaussianCountClosure

end

end
