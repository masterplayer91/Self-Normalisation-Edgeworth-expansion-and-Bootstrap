import PopulationSampling
import SampleEndpoint

noncomputable section
namespace SelfNormalized.RetainedJoin
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve PhysicalAssembly CoarseSample
open scoped BigOperators Topology

def scaleA (z : Bool) (s n p : ℕ) := if z then 0 else (wScale n p)^s

def third {p} (P:RowLaw p) := ∀i j k,(∫x:Vec p,x i*x j*x k ∂(P:Measure _))=0

def lawMode {p} (z:Bool) (P:RowLaw p) := z=true → third P

/-- The two remaining retained sampling inequalities, with all other terms fixed to their physical values. -/
def RetainedSampling {p n} (P:RowLaw p) (A:mat p) (s:ℕ) (q M K c precision L C Cdel D a b:ℝ) :=
  ∀(I:Fin p→Set ℝ), (∀j,(I j).OrdConnected) → (∀j,I j⊆Set.Icc (-sampleHeight M p D) (sampleHeight M p D)) →
  (exp (1-D))^4 ≤ gaussianBoundary A (box I) 0 →
  ∃ cap:ℝ→ℝ, Measurable cap ∧ (
    let τ:=(D*paperX n p)⁻¹
    |rectangleMass P n (box I)-(rowArray n P).real {x|modifiedStatistic τ cap x∈box I}| ≤ Cdel*(b*D^(q+1)+(b+a)^2) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ min (sieveCutoff D (L+1) C K 2) p → ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
     |(rowArray n P).real {x|J⊆violations I (modifiedStatistic τ cap x)}-testedQm P τ n (physicalCap L D) A {x|J⊆violations I x}| ≤
      exp (-(precision*D))*(c^i*(standardArray p).real {g | J⊆violations I (correlatedObservation A g)})))

/-- First choose the per-intersection exponential base c; request any positive precision; then choose L
in m=ceil(L D/log D), before the fixed sieve slope and Cramér projection order are supplied. -/
def Sampling (z:Bool) (s:ℕ) (q M κ K bC ρ:ℝ) : Prop :=
  ∃ c:ℝ,0≤c ∧ ∀ precision:ℝ,0<precision → ∃ L:ℝ,0<L ∧ ∀ C:ℝ,0<C →
  ∃ Cstar Cdel:ℝ,0<Cstar ∧ 0≤Cdel ∧ ∀ᶠ D:ℝ in atTop,
  ∀{n p:ℕ},0<n→0<p→
    let b:=tailScale n p q
    let a:=scaleA z s n p
    b+a=exp (1-D)→
    ∀(P:RowLaw p) (A:mat p),standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→lawMode z P→
    RetainedSampling (n:=n) P A s q M K c precision L C Cdel D a b

def Rate (z:Bool) (s:ℕ) (q M κ K bC ρ:ℝ):Prop :=
  ∃C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p) (A:mat p),
    standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→lawMode z P→
    let b:=tailScale n p q
    let a:=scaleA z s n p
    ∀T,isRectangle T→|rectangleMass P n T-expansion P A T s n|≤C*targetRate a b q (logCut (b+a))

def Localized {n p : ℕ} (P:RowLaw p) (A:mat p) (s:ℕ) (M D Z:ℝ):Prop :=
  ∀T,isRectangle T→
  let B:=T∩cube (sampleHeight M p D)
  rectangleMass P n (T\B)≤4*exp (1-D) ∧
  |expansion P A T s n-expansion P A B s n|≤4*Z*exp (1-D) ∧
  ∃E:Set (Vec p),isRectangle E ∧ B⊆E ∧ E⊆cube (sampleHeight M p D) ∧
    (exp (1-D))^4≤gaussianBoundary A E 0 ∧
    (B=E ∨ |expansion P A B s n|+|expansion P A E s n|≤2*Z*exp (1-D))

/-- Combination of Gaussian endpoint reduction, the true signed cumulant proxy, and the nonlinear retained sample estimates. -/
theorem join {n p s} (P:RowLaw p) (A:mat p) {q M κ K Cdel Ccoef c C L b a D Z:ℝ}
    (pp:0<p) (std:standardRows P) (sp:spectralBounds P κ K) (fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (kp:0<κ) (Kp:0<K) (d1:1≤D) (Ddef:D=logCut (b+a)) (eps:b+a=exp (1-D))
    (bp:0≤b) (ap:0≤a) (q0:0≤q) (cp:0<C) (cep:0≤Ccoef) (zp:0≤Z)
    (dp1:1≤physicalCap L D) (dup:(physicalCap L D:ℝ)≤D)
    (db:(physicalCap L D:ℝ)*log D≤(L+1)*D) (dc:C*(physicalCap L D:ℝ)≤D/2)
    (loc:Localized (n:=n) P A s M D Z)
    (samples:RetainedSampling (n:=n) P A s q M K c (momentExponent K c+2) L C Cdel D a b)
    (rare:∀(I:Fin p→Set ℝ),(∀j,(I j).OrdConnected)→(∀j,I j⊆Set.Icc (-sampleHeight M p D) (sampleHeight M p D))→
      ∀J:Finset (Fin p),|testedQm P (D*paperX n p)⁻¹ n (physicalCap L D) A {x|J⊆violations I x}|≤
        exp (C*physicalCap L D*log (exp 1*physicalCap L D*D)+C*physicalCap L D*log (1+(J.card:ℝ)))*
        (standardArray p).real {g|J⊆violations I (correlatedObservation A g)})
    (poly:∀T,isRectangle T→|testedQm P (D*paperX n p)⁻¹ n (physicalCap L D) A T-expansion P A T s n|≤
      Ccoef*sqrt (gaussianBoundary A T 0)*(b*D^q+a)):
    LocalizationInputs (n:=n) P A s b a q K c Cdel Ccoef 4 (4*Z) (2*Z) := by
  subst D
  let D:=logCut (b+a)
  intro T rt
  obtain ⟨crop,trim,⟨E,re,te,inC,gE,smallE⟩⟩:=loc T rt
  obtain ⟨I,eI,ord,ib⟩:=normalize_box A re inC (by positivity : 0<(exp (1-D))^4) gE
  subst E
  let S:=T∩cube (sampleHeight M p D)
  have rBd:b+a≤targetRate a b q D:=by
    unfold targetRate;linarith [mul_le_mul_of_nonneg_left (one_le_rpow d1 (by linarith : 0≤q+1)) bp]
  have er:exp (1-D)≤targetRate a b q D:=by rw [←eps];exact rBd
  refine ⟨S,I,Set.inter_subset_left,te,crop.trans (mul_le_mul_of_nonneg_left er (by norm_num)),
    trim.trans (mul_le_mul_of_nonneg_left er (by positivity)),
    smallE.imp id (fun h=>h.trans (mul_le_mul_of_nonneg_left er (by positivity))),?_⟩
  let τ:=(D*paperX n p)⁻¹
  let m:=physicalCap L D
  obtain ⟨cap,mc,del,proj⟩:=samples I ord ib gE
  obtain ⟨U,V,mU,mV,normalize,mass,_⟩:=commonSignedQm P A kp Kp std sp fac τ n m
  have rect:isRectangle (box I):=⟨I,ord,rfl⟩
  have coef:=poly (box I) rect
  have sqrt1:√(gaussianBoundary A (box I) 0)≤1:=by simpa using sqrt_le_sqrt (show gaussianBoundary A (box I) 0≤1 from measureReal_le_one)
  have retained:exp (-(4*D))≤gaussianBoundary A (box I) 0:=by
    apply le_trans _ gE;rw [←exp_nat_mul];apply exp_le_exp.mpr;norm_num;linarith
  have holder : CountHolder (gaussianWeight A I) (fun j=>intersection (gaussianWeight A I) {j}) K := by
    cases p with
    | zero=>omega
    | succ k=>exact GaussianCountClosure.countHolder_intervals P A Kp std sp fac I ord (fun j=>(ord j).measurableSet)
  refine ⟨⟨U,V,mU,mV,fun j=>(ord j).measurableSet,τ,cap,mc,m,C,L+1,cp.le,
    by exact_mod_cast (show 0<m from dp1),dup,db,dc,⟨normalize,retained,holder,del,?_,?_,?_⟩⟩⟩
  · intro i i1 i2 J hJ
    rw [mass _ (measurable_hit ord _)]
    exact proj i i1 i2 J hJ
  · intro i _ J hJ
    have eq : J.card=i := (mem_powersetCard.mp hJ).2
    rw [mass _ (measurable_hit ord _),←eq]
    exact rare I ord ib J
  · rw [mass _ (rect_measurable rect)]
    have dnn:0≤logCut (b+a):=by linarith
    have bn:0≤b*(logCut (b+a))^q+a:=by positivity
    exact coef.trans (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left sqrt1 cep) bn)
end SelfNormalized.RetainedJoin
