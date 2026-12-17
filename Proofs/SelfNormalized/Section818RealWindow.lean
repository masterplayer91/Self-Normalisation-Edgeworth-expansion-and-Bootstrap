import SelfNormalized.Section818RealCap
import SelfNormalized.Section818CoreRot
import SelfNormalized.Section818LargeWindow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

open SelfNormalized.WildCube (Parameters Data curve)

theorem all_directions [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (wgt:weightClass ν B) (bn:0≤B) (data:dataClass P M κ U)
    {x:Rows n p} (g:GoodMid P c Q x) (cp:0<c) (qn:0≤Q) (ru:rate n p≤1)
    (hn:1≤L*√(logSize n p)) (ts:|t|≤L*√(logSize n p)):
    AllCaps ν P c t L (exp (realCost B L Q c)) x:=by
  intro J o jk keep
  obtain ⟨lo,up⟩:=Finset.mem_Icc.mp jk
  exact core_condition wgt bn (rotated o P data) (rotated_mid o P x g) cp qn
    (coreIndex J) (fun j=>(mid_keep o x _ c).mpr (keep j)) lo up ru hn ts

/-- The simultaneous real-tilt bound for all retained subsets, all their
orientations, and every level in the band. No Cramér gap is used here. -/
theorem real_tilt_all (wgt:weightClass ν B) (mn:0≤M) (cp:0<c) (cu:c≤1) (ln:0≤L):
    ∃α:ℝ,1≤α ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → ∃E:Set (Rows n p),(sample P n).real E≤6*rate n p^2 ∧
    ∀x∉E, ∀t:ℝ,1≤L*√(logSize n p) → |t|≤L*√(logSize n p) → AllCaps ν P c t L α x:=by
  obtain ⟨w,hw⟩:=wgt.2.2.exists
  have bn:0≤B:=(abs_nonneg w).trans hw
  obtain ⟨Q,qp,f⟩:=good_mid (κ:=κ) (K:=U) mn cp cu
  refine ⟨exp (realCost B L Q c),cost_pos bn ln qp.le cp.le,?_⟩
  intro n p _ _ P data
  by_cases ru:rate n p≤1
  · refine ⟨{x|¬GoodMid P c Q x},f n p P data ru,?_⟩
    intro x hx t hn ts
    exact all_directions wgt bn data (not_not.mp hx) cp qp.le ru hn ts
  · refine ⟨Set.univ,?_,fun x hx=>False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    nlinarith only [one_le_pow₀ (n:=2) (le_of_not_ge ru)]

/-- Sum of actual paired tangent errors over every retained nonempty
block up to the truncation order. One event controls the whole window. -/
theorem all_widths_crossing {η β u γ : ℝ}
    (h : Parameters ν B η β M κ U u γ) (cp : 0 < c) (cu : c ≤ 1/8) (ln:0≤L) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, (|min s t-s| * (1+|s|) ≤ 1) → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      largeFull ν P A c t x < FineStrip.boundary s x := by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  obtain ⟨α,a1,e⟩:=real_tilt_all (κ:=κ) (U:=U) wt h.moment cp (by linarith:c≤1) ln
  obtain ⟨K,kp,win⟩:=large_window_crossing h cp cu L a1
  refine ⟨K+6,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  obtain ⟨E,ee,inside⟩:=win n p P A data fac s central
  obtain ⟨F,ff,cap⟩:=e n p P (Move.design data)
  refine ⟨E∪F,(measureReal_union_le ..).trans ((add_le_add ee ff).trans_eq
    (by rw [←add_mul,rate_squared])),?_⟩
  intro x hx t near high sh en
  exact inside x (fun z=>hx (Or.inl z)) t near high sh en
    (cap x (fun z=>hx (Or.inr z)) t high sh)

end OrdinaryWildThreeHalves.EvenFit
