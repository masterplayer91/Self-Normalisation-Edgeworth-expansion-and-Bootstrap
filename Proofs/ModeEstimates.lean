import RetainedJoin
import FullEndpoint

noncomputable section
namespace SelfNormalized.RetainedJoin
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve PhysicalAssembly CoarseSample
open scoped BigOperators Topology

theorem a_nonneg {z:Bool} {s n p} (wp:0≤wScale n p) : 0≤scaleA z s n p := by cases z <;> simp [scaleA,pow_nonneg wp]

theorem mode_regime {z:Bool} {s n p} (sz:z=true→s=2) (P:RowLaw p) (mode:lawMode z P)
    {D:ℝ} (bd:scaleA z s n p≤exp (1-D)):
    (wScale n p)^s≤exp (1-D) ∨ (s=2 ∧ third P) := by
  cases z with
  | false=>exact Or.inl bd
  | true=>exact Or.inr ⟨sz rfl,mode rfl⟩

def modeZ (z:Bool) (s:ℕ) (κ M:ℝ) := if z then 1 else rareConstant s κ M

theorem loc_mode {z:Bool} {s n p} (sz:z=true→s=2) (ss:2≤s) (hn:0<n) (hp:0<p) (P:RowLaw p) (A:mat p)
    {q M κ K D:ℝ} (q3:3≤q) (lo:(s+1:ℕ)≤q) (m0:0≤M) (kp:0<κ) (Kp:0<K) (d3:3≤D)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K) (fac:∀i j,(∑ l,A i l*A j l)=correl P i j)
    (mode:lawMode z P) (bd:scaleA z s n p≤exp (1-D)):
    Localized (n:=n) P A s M D (modeZ z s κ M) := by
  cases z with
  | false=>
    have wp:wScale n p≤1:=by
      by_contra! big
      have bpow:1<(wScale n p)^s:=one_lt_pow₀ big (by omega)
      have e1:exp (1-D)≤1:=exp_le_one_iff.mpr (by linarith)
      change (wScale n p)^s≤_ at bd
      linarith
    intro T ht;exact localized_sample_rectangles hn hp P A q3 lo m0 kp Kp (by linarith) std mom sp fac ht wp
  | true=>
    obtain rfl:=sz rfl
    intro T ht
    obtain ⟨sample,crop,E,rc,sub,bnd,g,adjust⟩:=localized_sample_rectangles_zero hn hp P A q3 m0 d3 std mom (mode rfl) fac ht
    refine ⟨sample,?_,E,rc,sub,bnd,g,?_⟩
    · dsimp [modeZ];linarith [exp_pos (1-D)]
    · simpa [modeZ] using adjust

def PolyMode (z:Bool) (s:ℕ) (L q M κ K C D:ℝ):Prop :=
  ∀{n p:ℕ},0<n→0<p→tailScale n p q≤exp (1-D)→scaleA z s n p≤exp (1-D)→
  ∀ (P:RowLaw p) (A:mat p) (T:Set (Vec p)),standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑ l,A i l*A j l)=correl P i j)→lawMode z P→isRectangle T→
    |testedQm P (D*paperX n p)⁻¹ n (physicalCap L D) A T-expansion P A T s n|≤
     C*sqrt (gaussianBoundary A T 0)*(tailScale n p q*D^q+scaleA z s n p)

theorem poly_mode {z:Bool} {s:ℕ} (sz:z=true→s=2) (ss:2≤s) {q M κ K L:ℝ}
    (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (m0:0≤M) (lp:0<L) (kp:0<κ) (Kp:0<K) :
    ∃C:ℝ,0<C ∧ ∀ᶠ D:ℝ in atTop,PolyMode z s L q M κ K C D := by
  cases z with
  | false=>
    obtain ⟨C,cp,ev⟩:=populationPolynomialApproximation s ss lo hi m0 lp kp Kp
    refine ⟨C,cp,?_⟩;filter_upwards [ev] with D h
    intro n p hn hp b a P A T std mom sp fac _ rect
    exact h hn hp b a P A T std mom sp fac rect
  | true=>
    obtain rfl:=sz rfl
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [populationZeroPolynomialApproximation (by norm_num at lo;exact lo) (by norm_num at hi;exact hi) m0 lp kp Kp] with D h
    intro n p hn hp b a P A T std mom sp fac mode rect
    simpa [scaleA] using h hn hp b P A T std mom sp fac rect (mode rfl)

def coarseH (s:ℕ) (κ M:ℝ):=uniformOrderConstant s (gaussianOrderConstant κ) M

theorem coarseH_nonneg (s:ℕ) (κ:ℝ) {M:ℝ} (m0:0≤M):0≤coarseH s κ M:=by
  have hgg:0≤gaussianOrderConstant κ:=by unfold gaussianOrderConstant;positivity
  unfold coarseH uniformOrderConstant;apply sum_nonneg;intro i _;apply sum_nonneg;intro d _;positivity

theorem coarse_coeff_mode {z:Bool} {s p n : ℕ} (sz:z=true→s=2) (P:RowLaw p) (A:mat p)
    {q M κ K:ℝ} (q3:3≤q) (lo:(s+1:ℕ)≤q) (m0:0≤M) (kp:0<κ) (Kp:0<K) (hn:0<n) (hp:0<p)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K) (fac:∀i j,(∑ l,A i l*A j l)=correl P i j)
    (mode:lawMode z P) {T:Set (Vec p)} (rect:isRectangle T) {j:ℕ} (hj:j∈range (s-1)):
    |((sqrt n)⁻¹)^(j+1)*signedCoefficient P A T s (j+1)|≤coarseH s κ M*(1+scaleA z s n p):=by
  cases z with
  | false=>
    apply coarsePopulationCoef hn hp P A T lo m0 kp Kp std mom sp fac rect
    have:=mem_range.mp hj;omega
  | true=>
    obtain rfl:=sz rfl
    have zj:j=0:=by have:=mem_range.mp hj;omega
    subst j
    have e:=CubicWord.zeroExpansion P q3 mom std (mode rfl) A T n
    rw [Specification.expansion_two_terms] at e
    have z0:(sqrt n)⁻¹*signedCoefficient P A T 2 1=0:=by linarith
    simpa [scaleA,z0] using coarseH_nonneg 2 κ m0
end SelfNormalized.RetainedJoin
