import SelfNormalized.Section827SymmetryPrediction
import SelfNormalized.Section827SymmetryKernel
import SelfNormalized.Section826RankEnclosure
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

/-- The common hypotheses needed for testing both symmetric Fourier
profiles at any level in the central interval. -/
def EvenProfile (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (n:ℕ) (c H U:ℝ) (ψ:ScatterSpace p→NumSpace p):Prop:=
  SmoothBand 4 (scatterOrder p) n H (boxProfile w χ ψ) ∧
  spectralWeight volume c (4*firstOrder p (scatterOrder p)) n U
    (scatterWeight 4 n (boxProfile w χ ψ))

structure EvenDesign (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (η c K H B U C:ℝ) (x:Rows n p):Prop where
  unit:χ 0=1
  center:∀t∈Icc η (1-η), chartWidth x t 0 = exactWidth x t 0
  floor:∀i,1/2≤sampleScatter (normalizedRows x) i i
  damp:PathDamping (rawFeature p 4) c x
  size:∑i,normalizedSize x i^2≤K
  reg:thirdRegular c B U (4*firstOrder p (scatterOrder p)) x
  fit:RankEnclosure w χ η C x
  inner:∀t∈Icc η (1-η),EvenProfile w χ n c H U (inset n (chartWidth x t))
  outer:∀t∈Icc η (1-η),EvenProfile w χ n c H U (outset n (chartWidth x t))

def evenBudget (p:ℕ) (c K U:ℝ):ℝ:=
  (4*smoothCost K)*(U*(expCost c (4*firstOrder p (scatterOrder p))+1))

theorem evenBudget_pos (p:ℕ) (cp:0<c) (kn:0≤K) (up:0<U):0<evenBudget p c K U:=by
  have co:0<smoothCost K:=by
    have:=scaleFactor_pos kn
    unfold smoothCost;positivity
  have z:=expCost_pos cp (4*firstOrder p (scatterOrder p))
  unfold evenBudget;positivity

theorem even_design_of_local [NeZero n] {x:Rows n p} {P:RowLaw p} {J:NumSpace p→ℝ}
    (ep:0<η) (eu:η≤1/2) (cp:0<c) (kn:0≤K) (un:0≤U) (dp:0<D)
    (tn:0≤T) (q:KernelLaw n T w J)
    (wt:∀f:RankPlane p→ℂ, SmoothBand 4 (scatterOrder p) n H f →
      spectralWeight volume c (4*firstOrder p (scatterOrder p)) n U (scatterWeight 4 n f))
    (ready:ChartReady η D H (correl P) χ)
    (le:1/(n:ℝ)^2≤η/(16*(p:ℝ)))
    (std:standardRows P)
    (near:‖scatterEntry (normalizedRows x)-correl P‖≤min D (1/2))
    (damp:PathDamping (rawFeature p 4) c x)
    (size:∑i,normalizedSize x i^2≤K):
    let B:=evenBudget p c K U
    EvenDesign w χ η c K H B U (T+B+scatterCost p K D) x:=by
  intro B
  let m:=4*firstOrder p (scatterOrder p)
  have reg:thirdRegular c B U m x:=third_of_size damp cp kn size un m
  obtain ⟨nd,ne⟩:=le_min_iff.mp near
  have hit(t)(ht:t∈Icc η (1-η)):χ 0=1 ∧ chartWidth x t 0 = exactWidth x t 0:=
    (ready le x nd t ht w q.wc q.bd).2.1 0 (fun _ _=>by simp [dp])
  refine ⟨(hit η ⟨le_rfl,by linarith⟩).1,fun t ht=>(hit t ht).2,?_,damp,size,reg,?_,?_,?_⟩
  · intro i
    let S:=scatterEntry (normalizedRows x)-correl P
    have h:‖S i i‖≤1/2:=(norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans ne)
    simp only [S,Real.norm_eq_abs,Pi.sub_apply,(std i).2] at h
    change 1/2≤scatterEntry (normalizedRows x) i i
    linarith only [(abs_le.mp h).1]
  · intro ν law t ht
    obtain ⟨clip,hit,lo,hi⟩:=ready le x nd t ht w q.wc q.bd
    exact prediction_sandwich q tn kn dp size reg wt law (ep.trans_le ht.1)
      (by linarith [ht.2]) χ (chartWidth x t) clip hit lo hi
  · intro t ht
    have lo:=(ready le x nd t ht w q.wc q.bd).2.2.1
    exact ⟨lo,wt _ lo⟩
  intro t ht
  have hi:=(ready le x nd t ht w q.wc q.bd).2.2.2
  exact ⟨hi,wt _ hi⟩

#print axioms even_design_of_local

end SelfNormalized.TwoRunBounds
end
