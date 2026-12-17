import Wild45.Coefficients
import Wild45.Lower
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/-- Scalar limiting root at signed displacement u. -/
def shiftCDF (T : Target) (u t : ℝ) : ℝ :=
  match T with
  | .upper => Φ (t*√(1+u^2) - u)
  | .absolute => if 0 ≤ t then
      Φ (t*√(1+u^2) - u) + Φ (t*√(1+u^2) + u) - 1 else 0

def fitCDF (ν : ProbabilityMeasure ℝ) (T : Target) (u t : ℝ) :=
  ∫ w, shiftCDF T (w*u) t ∂(ν : Measure ℝ)

def limitCut (ν : ProbabilityMeasure ℝ) (T : Target) (u b : ℝ) :=
  sInf {t | b ≤ fitCDF ν T u t}

def h (ν : ProbabilityMeasure ℝ) (T : Target) (u b : ℝ) :=
  shiftCDF T u (limitCut ν T u b)

def k (ν : ProbabilityMeasure ℝ) (T : Target) (u b : ℝ) :=
  ∫ w, h ν T (w*u) b ∂(ν : Measure ℝ)

/-- Same restricted inversion and empty-set convention as the sample rule. -/
def limitLevel (ν : ProbabilityMeasure ℝ) (T : Target) (η u a : ℝ) : ℝ := by
  classical
  let S := {b ∈ Set.Icc (η/2) (1-η/2) | a ≤ k ν T u b}
  exact if S.Nonempty then sInf S else 1-η/2

/-- Distribution of the absolute score on the Gaussian rank scale. -/
def scoreCDF (u b : ℝ) :=
  if b ≤ 0 then 0 else if 1 ≤ b then 1 else
    shiftCDF .absolute u (sInf {t | b ≤ G t})

def rankLimitCut (ν : ProbabilityMeasure ℝ) (u a : ℝ) :=
  sInf {b | a ≤ ∫ w, scoreCDF (w*u) b ∂(ν : Measure ℝ)}

def action (R : Rule) (η u a : ℝ) : ℝ :=
  match R with
  | .single T ν => h ν T u a
  | .doubleFit T ν => h ν T u (limitLevel ν T η u a)
  | .twoRun ν₁ ν₂ =>
    scoreCDF u (combine (rankLimitCut ν₁ u a) (rankLimitCut ν₂ u a))

def averaged (R : Rule) (η a x : ℝ) :=
  (action R η x a + action R η (-x) a)/2

/-- Deterministic local expansion at positive central thresholds. -/
def LocalExpansion (R : Rule) (η : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → level (side R) t ∈ Set.Ioo η (1-η) →
    let a := level (side R) t
    Tendsto (fun x : ℝ => (averaged R η a x - a) / x^(degree R))
      (𝓝[>] 0) (𝓝 (leading R t))

theorem distinct_limit (ep : 0 < η) (eu : η < 1/2) {R : Rule}
    (m : MomentData R) (e : LocalExpansion R η) :
    ∃ a ∈ Set.Ioo η (1-η), ∀ᶠ x : ℝ in 𝓝[>] 0, averaged R η a x ≠ a := by
  obtain ⟨t,tp,ha,hn⟩ := interior_coefficient ep eu m
  refine ⟨level (side R) t, ha, ?_⟩
  have he := e t tp ha
  dsimp only at he
  filter_upwards [he.eventually (isOpen_ne.mem_nhds hn)] with x hx
  intro eq
  apply hx
  rw [eq,sub_self,zero_div]

theorem zero_shift (T : Target) {t : ℝ} (tp : 0 ≤ t) :
    shiftCDF T 0 t = level T t := by
  cases T <;> simp [shiftCDF, level, absolute_level tp, tp] <;> ring

theorem absolute_reflection (u t : ℝ) :
    shiftCDF .absolute (-u) t = shiftCDF .absolute u t := by
  simp [shiftCDF,sub_eq_add_neg,add_comm]
theorem rank_reflection (u b : ℝ) : scoreCDF (-u) b = scoreCDF u b := by
  simp [scoreCDF,absolute_reflection]
theorem run_reflection (ν : ProbabilityMeasure ℝ) (u a : ℝ) :
    rankLimitCut ν (-u) a = rankLimitCut ν u a := by
  simp [rankLimitCut,mul_neg,rank_reflection]
theorem h_reflection (ν : ProbabilityMeasure ℝ) (u a : ℝ) :
    h ν .absolute (-u) a = h ν .absolute u a := by
  simp [h,limitCut,fitCDF,mul_neg,absolute_reflection]
theorem level_reflection (ν : ProbabilityMeasure ℝ) (u η a : ℝ) :
    limitLevel ν .absolute η (-u) a = limitLevel ν .absolute η u a := by
  have eq : k ν .absolute (-u) = k ν .absolute u := by
    funext b
    simp [k,mul_neg,h_reflection]
  unfold limitLevel
  rw [eq]

theorem even_action {R : Rule} (s : side R = .absolute) (η a x : ℝ) :
    averaged R η a x = action R η x a := by
  cases R with
  | single T ν =>
    change T = .absolute at s
    subst T
    simp only [averaged,action,h_reflection]
    ring
  | doubleFit T ν =>
    change T = .absolute at s
    subst T
    simp only [averaged,action,level_reflection,h_reflection]
    ring
  | twoRun ν₁ ν₂ =>
    simp only [averaged,action,run_reflection,rank_reflection]
    ring

end Wild45
#print axioms Wild45.distinct_limit
#print axioms Wild45.even_action
