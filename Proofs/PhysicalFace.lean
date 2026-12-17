import FaceHolomorphic
import Whitening

/-! The mixed derivative bound on actual sampling-space Gaussian orthants,
with any choice of open and closed test faces. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory ProbabilityTheory Set Real Filter Matrix
open scoped BigOperators Topology
open SelfNormalized.Occupancy SelfNormalized.Specification SelfNormalized.WildFourier
variable {k : ℕ}

def pack (x : Params k) : PairPlane k :=
  (fun i=>(x (.inl i):ℂ), fun i=>(x (.inr i):ℂ))

private theorem param_path (x : Params k) (j : Slot k) (t : ℝ) :
    pack (Function.update x j (x j+t)) = pack x + (t:ℂ) • eSlot j := by
  cases j with
  | inl j =>
    apply Prod.ext
    · funext i; by_cases h : i=j <;> simp [pack,eSlot,h,Pi.smul_apply]
    · funext i; simp [pack,eSlot]
  | inr j =>
    apply Prod.ext
    · funext i; simp [pack,eSlot]
    · funext i; by_cases h : i=j <;> simp [pack,eSlot,h,Pi.smul_apply]

theorem real_word {f : Params k → ℝ} {F : PairPlane k → ℂ} {x : Params k}
    (an : AnalyticAt ℂ F (pack x))
    (germ : f =ᶠ[𝓝 x] (fun y => (F (pack y)).re)) (w : List (Slot k)) :
    evalWord f w x = (wordD F w (pack x)).re := by
  have pc : Continuous (@pack k) := by unfold pack; fun_prop
  induction w generalizing x with
  | nil => exact germ.self_of_nhds
  | cons j w ih =>
    let p := fun t : ℝ => Function.update x j (x j+t)
    have hp : Continuous p := by unfold p;fun_prop
    have p0 : p 0=x := by simp [p]
    have ht : Tendsto p (𝓝 0) (𝓝 x) := p0 ▸ hp.continuousAt.tendsto
    have e : (fun t=>evalWord f w (p t)) =ᶠ[𝓝 0]
          (fun t : ℝ => (wordD F w (pack x+(t:ℂ) • eSlot j)).re) := by
      filter_upwards [ht.eventually (pc.continuousAt.tendsto.eventually an.eventually_analyticAt),
        ht.eventually germ.eventuallyEq_nhds] with t ha he
      rw [← param_path]; exact ih ha he
    have az : AnalyticAt ℂ (wordD F w) (pack x + (0:ℂ) • eSlot j) := by simpa using analytic_mixed an w
    have line := az.differentiableAt.comp 0
      (((hasDerivAt_id (0:ℂ)).smul_const (eSlot j)).const_add (pack x)).differentiableAt
    exact e.deriv_eq.trans (line.hasDerivAt.real_of_complex.deriv)

def facePreimage (A : Mat k) (strict : Fin k → Bool) (t : Fin k → ℝ) :=
  A.mulVec ⁻¹' ProjectedSandwich.event strict t

theorem eventMeas' (strict : Fin k→Bool) (t : Fin k→ℝ) :
    MeasurableSet (ProjectedSandwich.event strict t) := by
  simp only [ProjectedSandwich.event, setOf_forall]
  apply MeasurableSet.iInter
  intro j
  cases b : strict j
  · exact measurableSet_le measurable_const (measurable_pi_apply j)
  · exact measurableSet_lt measurable_const (measurable_pi_apply j)

theorem preimageMeas (A : Mat k) (strict : Fin k→Bool) (t : Fin k→ℝ) :
    MeasurableSet (facePreimage A strict t) := by
  apply (eventMeas' strict t).preimage
  apply measurable_pi_lambda
  intro i; unfold Matrix.mulVec dotProduct; fun_prop

private theorem root_real {v : ℝ} (hv : -1≤v) :
    ProjectionDisk.sqrtCurvature (v:ℂ) =
      ((Real.sqrt (1+v)-1-v/2:ℝ):ℂ) := by
  have h:=Complex.ofReal_cpow (x:=1+v) (by linarith : 0≤1+v) (1/2)
  rw [← Real.sqrt_eq_rpow] at h
  unfold ProjectionDisk.sqrtCurvature
  push_cast at h ⊢
  convert congrArg (fun z:ℂ=>z-1-v/2) h.symm using 1; norm_num

theorem physical_value (A B : Mat k) (ri : A*B=1) (strict : Fin k → Bool)
    (t : Fin k→ℝ) (x : Params k) (hx : ∀ i, -1<x (.inr i)) :
    shiftedEvent B t (facePreimage A strict t) (pack x) =
      (gaussianBoundary A (ProjectedSandwich.event strict t) x : ℂ) := by
  let l := fun i => x (.inl i)-t i*(Real.sqrt (1+x (.inr i))-1)
  have z (i : Fin k) : shift t (pack x).1 (pack x).2 i = (l i:ℂ) := by
    unfold shift pack l
    simp only [root_real (hx i).le];push_cast;ring
  have hz (i : Fin k) : lift B (shift t (pack x).1 (pack x).2) i = ((B.mulVec l i:ℝ):ℂ) := by
    simp [lift, Matrix.mulVec, dotProduct,z]
  have ab : A.mulVec (B.mulVec l)=l := by rw [Matrix.mulVec_mulVec,ri,Matrix.one_mulVec]
  simp only [shiftedEvent,hz,Complex.ofReal_re,Complex.ofReal_im]
  change (∫ g in facePreimage A strict t, wickIntegrand (B.mulVec l) 0 g ∂gaussianColumn k) = _
  rw [GaussianAnalytic.wick_real (facePreimage A strict t) (preimageMeas A strict t)]
  apply congrArg Complex.ofReal
  unfold gaussianBoundary
  change (gaussianColumn k).real _ = (gaussianColumn k).real _
  congr 1
  ext g
  change (∀ j, face (strict j) (t j) (A.mulVec (B.mulVec l + g) j)) ↔
         ∀ j, face (strict j) (t j) ((A.mulVec g j + x (.inl j))/Real.sqrt (1+x (.inr j)))
  rw [Matrix.mulVec_add,ab]
  apply forall_congr'
  intro j
  have pos : 0 < Real.sqrt (1+x (.inr j)) := Real.sqrt_pos.mpr (by linarith [hx j])
  cases e : strict j
  · change l j + A.mulVec g j ≥ _ ↔ _ ≤ _ / _
    rw [le_div_iff₀ pos];dsimp [l]; constructor <;> intro H <;> linarith
  · change l j + A.mulVec g j > _ ↔ _ < _ / _
    rw [lt_div_iff₀ pos];dsimp [l]; constructor <;> intro H <;> linarith

theorem physical_word (A B : Mat k) (ri : A*B=1) (strict : Fin k → Bool)
    (t : Fin k→ℝ) (w : List (Slot k)) :
    evalWord (gaussianBoundary A (ProjectedSandwich.event strict t)) w 0 =
       (wordD (shiftedEvent B t (facePreimage A strict t)) w 0).re := by
  have p0 : pack (0:Params k)=0 := by ext <;> simp [pack]
  rw [←p0]
  apply real_word
  · exact shifted_analytic _ _ _ _ (by simp [pack])
  · have near (i : Fin k) : ∀ᶠ x : Params k in 𝓝 0, -1<x (.inr i) := by
      have c : Continuous (fun x : Params k => x (Sum.inr i)) := continuous_apply _
      exact continuousAt_const.eventually_lt c.continuousAt (by simp)
    filter_upwards [Filter.eventually_all.mpr near] with x hx
    simp [physical_value A B ri strict t x hx]

end SelfNormalized.RareGaussian
