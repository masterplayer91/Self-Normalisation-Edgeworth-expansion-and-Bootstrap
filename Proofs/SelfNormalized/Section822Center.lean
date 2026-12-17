import SelfNormalized.Section822Pair
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def common (n:ℕ) (a:Fin k→ℂ) (s D:ℝ) (h:Vec p→ℝ) (x:Vec p) :=
  ((∑j,a j)/(n:ℂ))*((s:ℂ)/2+((√D:ℝ):ℂ)*(h x:ℂ))

def shift (n:ℕ) (a:Fin k→ℂ) (s D:ℝ) (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :=
  Dq n a s J x - common n a s D h x

theorem center [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (a:Fin k→ℂ) (s D:ℝ) (J:Fin k→Fin p) :
    let f := fun x => 1+core (Z n a J x) (shift n a s D J h x)
    Integrable f (P:Measure (Vec p)) ∧
      (∫x, f x ∂(P:Measure (Vec p)))=1+popQuadraticForm P J a/(2*n) := by
  intro f
  let g := fun x:Vec p=>obsPoly a s (rawBlockRow n J x)
  have gi:Integrable g (P:Measure (Vec p)) := by
    let Y := fun x:Vec p=>outer (rawBlockRow n J x)
    have yi (j l:Fin k) : Integrable (fun x=>Y x j l) (P:Measure (Vec p)) := by
      simp only [Y,outer,rawBlockRow,div_mul_div_comm]
      exact ((cross_int data (J j) (J l)).1.div_const _)
    have ii:=(quadratic_integral (P:Measure (Vec p)) a s Y yi).1
    have e:g=fun x=>1+Z n a J x+quad a s (Y x) := by
      funext x
      unfold Y;rw [←core_row];unfold g obsPoly Z core;ring
    rw [e]
    exact ((integrable_const _).add (Z_mean data n a J).1).add ii
  have ci:Integrable (common n a s D h) (P:Measure (Vec p)) :=
    ((integrable_const _).add ((sc.int.ofReal (𝕜:=ℂ)).const_mul _)).const_mul _
  have e:f=fun x=>g x-Z n a J x+common n a s D h x := by
    funext x;unfold f g shift core obsPoly Dq Z;ring
  rw [e]
  obtain ⟨zi,ze⟩:=Z_mean data n a J
  refine ⟨(gi.sub zi).add ci,?_⟩
  rw [integral_add (f:=fun x=>g x-Z n a J x) (gi.sub zi) ci,integral_sub gi zi,ze]
  unfold g common
  rw [pop_polynomial_mean P data J a s,integral_const_mul,
    integral_add (integrable_const ((s:ℂ)/2)) (g:=fun x:Vec p=>((√D:ℝ):ℂ)*(h x:ℂ)) ((sc.int.ofReal (𝕜:=ℂ)).const_mul _),
    integral_const_mul,integral_complex_ofReal,sc.zero,integral_const]
  simp;ring

end OrdinaryWildThreeHalves.EvenFit.Signed
