import LawFromActualBands
import PhysicalCapDamping
section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier
open SelfNormalized.ProjectionDisk SelfNormalized.ShiftedInversion SelfNormalized.ProjectedSandwich
open SelfNormalized.WildFourier

/-- The available bound on the actual sampling transform. Its only distributional
quantity is the one-row, real exponential normalizer. Everything else is numerical. -/
def sampleCapEnvelope {p k : ℕ} (P : RowLaw p) (n : ℕ) (J : Finset (Fin p))
    (D E : Fin k → Fin p → ℝ) (t a ξ : Vec k)
    (τ d K b ρ : ℝ) : ℝ :=
  let q0 := 10*K*d^2
  let row := cutPhase J τ (arraySource a D) (arraySource a E)
  let z := ∫ y, exp (row y) ∂(P:Measure _)
  let θ j := -contour a ξ j*(t j:ℂ)
  let L j := exp (|(θ j).re| * q0)
  let U j := ‖θ j‖ * q0
  z^n * (exp (-(n:ℝ)*((1-ρ^2)/8)*min 1 ((∑ j ∈ J,(arraySource ξ D j)^2)/b^2)) *
    ∏ j,(1+4*π*(L j+1+L j*((U j)^2+U j))))

/-- The true-law bounds used in the inversion are obtained from the original
row. No inequality for the transform of the sampled statistic is an input. -/
theorem sampleCap_relative {p n k m dim : ℕ} (P : RowLaw p)
    (I : Finset (Fin p)) (hI : I.Nonempty) (hk : I.card ≤ dim)
    {q M τ b ρ₀ ρ : ℝ} (hmo : momentBound P q M) (hq : 2 ≤ q) (htau : 0 < τ)
    (hb : 0 < b) (hρ₀ : 0 ≤ ρ₀) (hρ : ρ < 1) (hC : projectedGap P dim b ρ₀)
    (B C Q : Fin k → Fin p → ℝ) (tcap : Vec k) {bcap Kχ : ℝ}
    (χ χ' χ'' : ℝ → ℝ) (c1 : ∀ y, HasDerivAt χ (χ' y) y)
    (c2 : ∀ y, HasDerivAt χ' (χ'' y) y) (c3 : Continuous χ'')
    (hbc : 0 < bcap) (bc : bcap ≤ 1/4) (hKχ : 0 ≤ Kχ)
    (sz : ∀ y, |χ y| ≤ Kχ ∧ |χ' y| ≤ Kχ ∧ |χ'' y| ≤ Kχ)
    (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0 ∧ χ' y = 0 ∧ χ'' y = 0)
    (A R : Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (diag:∀i,R i i=1)
    (rs:∀i j,R i j=R j i) {κ K σ h d c D ε H J:ℝ}
    (hκ:0<κ) (hK:0<K) (hs:0<σ) (hσ:σ≤1) (hd:0<d) (hh:0≤h) (hc:0<c)
    (he:0≤ε) (hH:0≤H) (hJ:0≤J) (hDn:D^2 ≤ n)
    (lo:∀z,κ*(∑i,(z i)^2)≤GaussianOrthant.bil R z z)
    (hi:∀z,GaussianOrthant.bil R z z≤K*(∑i,(z i)^2))
    (s:Fin k→Bool) (t:Vec k) (ht:∀i,|t i|≤h) (g : Vec k→ℝ)
    (hm:Measurable g) (hg:MemLp g 2 (factorLaw A)) :
    let μ := (Measure.pi (fun _ : Fin n => (P:Measure (Vec p)))).map (sampleCap I B C Q tcap τ bcap χ)
    let G:=factorLaw A
    let f:=Specification.gaussianBoundary A (event s t) 0
    let rad:=2*((κ⁻¹/κ)*((k:ℝ)*(h+d)^2)+(k:ℝ))
    let T (a z:Vec k):=transform μ (fun _=>1) id a (σ⁻¹ • z)
    let S (a z:Vec k):=transform G g id a (σ⁻¹ • z)
    let Z (a:Vec k):=exp (GaussianOrthant.bil R a a/2)
    let N (a z:Vec k):=sampleCapEnvelope P n I B C tcap a (σ⁻¹ • z) τ bcap Kχ b ρ
    let F:=exp (-(κ⁻¹*((k:ℝ)*(h+1)^2))/2)/(sqrt (π/(K⁻¹/2)))^k
    let W:=frequencyCost k (max m k) σ c D n ((H+1)*ε) (H+J) H
    let E:=W*exp (σ^2*rad/2)*(2*exp (K/2)*exp (1+κ⁻¹/2)*sqrt (π/(K⁻¹/2)))^k
    let v:=(k:ℝ)*(2*(sqrt (2*π))⁻¹*d)
    let ω:=(k:ℝ)*σ^2/d^2
    let e:=sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))))
    let normG:=sqrt (∫x,(g x)^2 ∂G)
    (∀ a,(∑ i,(a i)^2)≤rad →
       ρ₀ + 2*exp (2*exponentBound I τ (arraySource a B) (arraySource a C))*
         firstMomentBound I M (arraySource a B) (arraySource a C) + 2*(I.card*(M/τ^q)) ≤ ρ) →
    (∀a,(∑i,(a i)^2)≤rad → Integrable (fun x=>exp (dot a x)) μ ∧
        Integrable (fun x=>g x*exp (dot a x)) G ∧
        (∀z, energy σ z≤D^2 → ‖T a z-S a z‖ ≤ Z a*ε^2) ∧
        (∀z, energy σ z≤D^2 →
          N a z+‖S a z‖ ≤ Z a*(2*H)*exp (-(2*c)*min (energy σ z) n)) ∧
        (∀z, D^2<energy σ z →
          N a z ≤ Z a*H*(1+energy σ z)^k*exp (-c*min (energy σ z) n)) ∧
        (∀z, D^2<energy σ z →
          ‖S a z‖ ≤ Z a*J*(1+energy σ z)^m*exp (-c*energy σ z))) →
    |μ.real (event s t)-∫x in event s t,g x ∂G| ≤
       (E+(E*v+ω+normG*(e+ω))/F)*f := by
  intro μ G f rad T S Z N F W E v ω e normG budget bands
  have mχ : Measurable χ := (continuous_iff_continuousAt.mpr (fun y=>(c1 y).continuousAt)).measurable
  have mcap := sampleCap_meas (n:=n) I B C Q tcap τ bcap χ mχ
  letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (P:Measure (Vec p)))) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ _ (fun _ => inferInstanceAs (IsProbabilityMeasure (P:Measure (Vec p))))
  letI : IsProbabilityMeasure μ :=
    isProbabilityMeasure_map mcap.aemeasurable
  apply relative_from_actual_bands (m:=m) μ A R fac diag rs hκ hK hs hσ hd hh hc he hH hJ hDn
    lo hi s t ht g hm hg
  intro a ha
  obtain ⟨im,is_,low,inner,outer,signed⟩:=bands a ha
  have raw (z : Vec k) : ‖T a z‖ ≤ N a z := by
    let ξ := σ⁻¹ • z
    let rr := ∑ j ∈ I,(arraySource ξ B j)^2
    have hr : 0≤rr := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have dr := sampleCap_transform_plateau (n:=n) P I hI hk hmo hq htau hb hρ₀ hρ hC B C Q
      tcap a ξ (sqrt_nonneg rr) (Real.sq_sqrt hr).le (budget a ha) χ χ' χ''
      c1 c2 c3 hbc bc hKχ sz off
    simpa only [N,T,μ,ξ,sampleCapEnvelope,Real.sq_sqrt hr] using dr
  exact ⟨im,is_,low,fun z hz=>(add_le_add_right (raw z) _).trans (inner z hz),
    fun z hz=>(raw z).trans (outer z hz),signed⟩
end SelfNormalized.CutProjection
end
end
