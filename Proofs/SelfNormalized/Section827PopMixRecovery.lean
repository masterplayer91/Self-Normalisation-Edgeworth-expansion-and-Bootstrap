import SelfNormalized.Section827PopMixTransfer
import SelfNormalized.Section827TaylorGaussian
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n] {d₀ x:Rows n p} {D H H' T K:ℝ} {k k':ℕ}
  {χ:ScatterSpace p→ℝ} {w:NumSpace p→ℂ} {J:NumSpace p→ℝ}

theorem poly_integral (kn:0≤K) (sz:∑i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) c x) (cp:0<c)
    (hn:0≤H) {f:RankPlane p→ℂ} (hf:SmoothBand 4 k n H f):
    let g:=scatterWeight 4 n f
    Integrable (fun z=>g z*evenPolynomial 1 x z) ∧
      (∫z,g z*evenPolynomial 1 x z).re=
      (∫z,g z*gaussCF x z).re+jetAdjustment g 1 x:=by
  intro g
  obtain ⟨U,up,wt⟩:=spectral_of_smoothBand p cp hn 4 k
  have i:=gaussWeight_int x (wt n _ hf)
  have j:=(jet_adjust kn sz damp cp up.le (wt n _ hf) (r:=1) (by norm_num)).1
  have eq:(fun z=>g z*evenPolynomial 1 x z)=(fun z=>scatterWeight 4 n f z*gaussCF x z+
    scatterWeight 4 n f z*(polynomialLayer 1 x z 1+polynomialLayer 1 x z 2)):=by
    funext z;unfold g evenPolynomial;ring
  rw [eq,integral_add i j]
  exact ⟨i.add j,rfl⟩

/-- The population prediction conditionally on these rows agrees with the
fitted r=1 correction up to the explicit Gaussian face cost. -/
theorem transferred_adjustment
    (dp:0<D) (hd:d₀∉badScatter P n D) (hx:x∉badScatter P n D)
    (unit:∀v,(∀i j,|v (quadraticSlot i j)|<D) → χ v=1)
    (kn:0≤K) (sz:∑i,normalizedSize x i^2≤K)
    (damp:PathDamping (rawFeature p 4) c x) (cp:0<c)
    (hn:0≤H) (hn':0≤H')
    (hf:SmoothBand 4 k n H (boxProfile w χ (chartWidth d₀ a)))
    (hg:SmoothBand 4 k' n H' (boxProfile w χ (chartWidth x a)))
    (q:KernelLaw n T w J) (tn:0≤T)
    (close:chartWidth x a 0=exactWidth x a 0)
    (ap:0<a) (au:a<1) (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j):
    |(∫z,translate (center d₀) (jetBand w χ d₀ (a,0)) z*(scatterPhase z x*evenPolynomial 1 x z)).re-
      (a+jetAdjustment (jetBand w χ x (a,0)) 1 x)|≤(T+16*p)/(n:ℝ)^2:=by
  have fi:Integrable (fun z=>translate (center d₀) (jetBand w χ d₀ (a,0)) z*
      (scatterPhase z x*evenPolynomial 1 x z)):=by
    simp only [jetBand,add_zero,scatter_product,←shift_weight]
    exact (poly_integral kn sz damp cp hn (shift_smooth hf (shift d₀ x))).1
  have gi:Integrable (fun z=>jetBand w χ x (a,0) z*evenPolynomial 1 x z):=by
    simp only [jetBand,add_zero]
    exact (poly_integral kn sz damp cp hn' hg).1
  rw [jet_transfer dp hd hx unit hf hg fi gi]
  simp only [jetBand,add_zero]
  rw [(poly_integral kn sz damp cp hn' hg).2,add_sub_add_right_eq_sub]
  exact gaussian_box q tn hn' hg (unit 0 (fun _ _=>by simpa using dp))
    (by intro i;rw [close,sub_self,abs_zero];positivity) ap au diag

#print axioms transferred_adjustment
end SelfNormalized.TwoRunBounds.Pop
end
