import SampleWickRelative
import MixedWickFace
import ProjectedContour
section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier
open SelfNormalized.ProjectionDisk SelfNormalized.ShiftedInversion SelfNormalized.ProjectedSandwich
open SelfNormalized.WildFourier SelfNormalized.GaussianSymbols SelfNormalized.OperatorCylinder
set_option maxHeartbeats 1500000 in
/-- The inversion comparison specialized to the actual clipped observation and
to the Wick density of a given finite signed polynomial. All integrability,
signed spectral damping, and L² boundary costs are proved from a local
polynomial bound. No independent hypotheses about a signed distribution or
about the high-frequency empirical characteristic function are imposed. -/
theorem literal_projection_relative {p n k m dim : ℕ} (P : RowLaw p)
    (I : Finset (Fin p)) (hI : I.Nonempty) (hk : I.card ≤ dim)
    {q M τ b ρ₀ ρ : ℝ} (hmo : momentBound P q M) (hq : 2 ≤ q) (htau : 0 < τ)
    (hb : 0 < b) (hρ₀ : 0 ≤ ρ₀) (hρ : ρ < 1) (hC : projectedGap P dim b ρ₀)
    (B Q : Fin k → Fin p → ℝ) (t : Vec k) {bcap Kχ : ℝ}
    (χ χ' χ'' : ℝ → ℝ) (c1 : ∀ y, HasDerivAt χ (χ' y) y)
    (c2 : ∀ y, HasDerivAt χ' (χ'' y) y) (c3 : Continuous χ'')
    (hbc : 0 < bcap) (bc : bcap ≤ 1/4) (hKχ : 0 ≤ Kχ)
    (sz : ∀ y, |χ y| ≤ Kχ ∧ |χ' y| ≤ Kχ ∧ |χ'' y| ≤ Kχ)
    (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0 ∧ χ' y = 0 ∧ χ'' y = 0)
    (A L R : Matrix (Fin k) (Fin k) ℝ) (inv:L*A=1) (ab:A*L=1) (fac:A*A.transpose=R) (diag:∀i,R i i=1)
    (rs:∀i j,R i j=R j i) {κ K σ h d c D ε H P0 r0:ℝ}
    (hκ:0<κ) (hK:0<K) (hs:0<σ) (hσ:σ≤1) (hd:0<d) (hh:0≤h) (hc:0<c)
    (he:0≤ε) (hH:0≤H) (hP0:0≤P0) (p0h:P0≤H) (hr:0<r0) (hr1:r0≤1) (hDn:D^2 ≤ n) (dc:4*c≤κ)
    (lo:∀z,κ*(∑i,(z i)^2)≤GaussianOrthant.bil R z z)
    (hi:∀z,GaussianOrthant.bil R z z≤K*(∑i,(z i)^2))
    (s:Fin k→Bool) (ht:∀i,|t i|≤h)
    (V:Matrix (Fin k) (Fin k) ℝ) (vh:V*(A*A.transpose)=1) {l:ℝ} (hl:0<l)
    (vl:∀x:Vec k,l*qsize x≤GaussianOrthant.bil V x x) :
    let C:=affineLoads Q t
    let cs:=loadedMomentTerms P I B Q n m τ
    let JP:=canonicalJet L (1:Vec k) t cs
    let sig:=fun z:Plane k=>applySource z JP
    let J:=((m+1:ℕ):ℝ)*P0
    let μ := (Measure.pi (fun _ : Fin n => (P:Measure (Vec p)))).map (sampleCap I B C Q t τ bcap χ)
    let f:=Specification.gaussianBoundary A (event s t) 0
    let rad:=2*((κ⁻¹/κ)*((k:ℝ)*(h+d)^2)+(k:ℝ))
    let T (a z:Vec k):=transform μ (fun _=>1) id a (σ⁻¹ • z)
    let poly (a z:Vec k):=sig (whiteZ A a (σ⁻¹ • z))
    let S (a z:Vec k):=orthantJetSymbol A (1:Vec k) t cs (contour a (σ⁻¹ • z))
    let Z (a:Vec k):=exp (GaussianOrthant.bil R a a/2)
    let N (a z:Vec k):=sampleCapEnvelope P n I B C t a (σ⁻¹ • z) τ bcap Kχ b ρ
    let F:=exp (-(κ⁻¹*((k:ℝ)*(h+1)^2))/2)/(sqrt (π/(K⁻¹/2)))^k
    let W:=frequencyCost k (max m k) σ c D n ((H+1)*ε) (H+J) H
    let E:=W*exp (σ^2*rad/2)*(2*exp (K/2)*exp (1+κ⁻¹/2)*sqrt (π/(K⁻¹/2)))^k
    let v:=(k:ℝ)*(2*(sqrt (2*π))⁻¹*d)
    let ω:=(k:ℝ)*σ^2/d^2
    let e_:=sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))))
    let normG:=sqrt ((m.factorial:ℝ)*P0^2/(r0^m)^2)
    (∀z:Plane k,(∀j,‖z j‖≤r0) → ‖sig z‖≤P0) →
    (∀ a,(∑ i,(a i)^2)≤rad →
       ρ₀ + 2*exp (2*exponentBound I τ (arraySource a B) (arraySource a C))*
         firstMomentBound I M (arraySource a B) (arraySource a C) + 2*(I.card*(M/τ^q)) ≤ ρ) →
    (∀ a,(∑i,(a i)^2)≤rad →
      (∀ z, energy σ z≤D^2 → ‖T a z-S a z‖ ≤ Z a*ε^2) ∧
      (∀ z, energy σ z≤D^2 → ‖poly a z‖≤P0) ∧
      (∀ v : Vec k, (∑ j,(v j)^2)=1 → ∀ w : ℂ, ‖w‖=1 →
        ‖sig (fun j=>(whiteReal A a j:ℂ)+((whiteReal A v j:ℂ)*Complex.I)*w)‖≤P0) ∧
      (∀ z, energy σ z≤D^2 →
        N a z ≤ Z a*H*exp (-(2*c)*min (energy σ z) n)) ∧
      (∀ z, D^2<energy σ z →
        N a z ≤ Z a*H*(1+energy σ z)^k*exp (-c*min (energy σ z) n))) →
    |μ.real (event s t)-(cs.map (fun v=>v.1*evalWord (gaussianBoundary A (faceSet Finset.univ (1:Vec k) t)) v.2 0)).sum| ≤
       (E+(E*v+ω+normG*(e_+ω))/F)*f  := by
  intro C cs JP sig J μ f rad T poly S Z N F W E v ω e_ normG p0 budget bands
  let c0:=coeffOf JP
  let e0:=exponentOf JP
  have deg0 : JP.totalDegree ≤ m:=projected_jet_degree _ _ _ _ _ _ _
  have deg i := (exponent_degree JP i).trans deg0
  have pt (z:Plane k) : ordinaryPolynomial (fun i=>(c0 i:ℂ)) e0 z=sig z:=ordinary_eval JP z
  have pp (a:Vec k) (z:Vec k) : sig (whiteZ A a z) * Complex.exp ((∑ j,(whiteZ A a z j)^2)/2)=
      orthantJetSymbol A (1:Vec k) t cs (contour a z) := by
    rw [jetPoly_symbol]
    change applySource _ (whitePoly L _) * _ = _
    rw [show applySource (whiteZ A a z) (whitePoly L (jetPoly 1 t cs))=applySource (contour a z) (jetPoly 1 t cs) from white_cancel A L ab _ _]
    exact mul_comm _ _
  have est:=wick_projection_relative (m:=m) P I hI hk hmo hq htau hb hρ₀ hρ hC B C Q t
    χ χ' χ'' c1 c2 c3 hbc bc hKχ sz off A L R inv fac diag rs hκ hK hs hσ hd hh hc he
    hH hP0 p0h hr hr1 hDn dc lo hi s t ht c0 e0 (exponents_injective JP) deg
    (fun z hz=>(pt z).symm ▸ p0 z hz) budget (by
      intro a ha
      obtain ⟨low,loc,line,ni,no⟩:=bands a ha
      refine ⟨?_,?_,?_,ni,no⟩
      · intro z hz; dsimp only;rw [pt,pp];exact low z hz
      · intro z hz;dsimp only;rw [pt];exact loc z hz
      · intro v hv w hw;rw [pt];exact line v hv w hw)
  have sign:=canonical_mixed_orthant A L V inv ab (fun j=>fac ▸ diag j) vh hl vl s t cs
  rw [←sign]
  exact est
end SelfNormalized.CutProjection
end
end
