import LiteralProjection
import LiteralLowBands
import PhysicalEnvelope
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments
open SelfNormalized.EndpointVariance SelfNormalized.RowCoefficient SelfNormalized.GaussianSymbols
open SelfNormalized.OperatorCylinder SelfNormalized.ProjectedSandwich SelfNormalized.ShiftedInversion

def projectedRelativeCost (k n m:ℕ) (κ K h w σ c d ε P0:ℝ) : ℝ :=
  let H:=max P0 (2*capCost^k)
  let J:=((m+1:ℕ):ℝ)*P0
  let rad:=2*((κ⁻¹/κ)*((k:ℝ)*(h+w)^2)+(k:ℝ))
  let F:=exp (-(κ⁻¹*((k:ℝ)*(h+1)^2))/2)/(sqrt (π/(K⁻¹/2)))^k
  let W:=frequencyCost k (max m k) σ c d n ((H+1)*ε) (H+J) H
  let E:=W*exp (σ^2*rad/2)*(2*exp (K/2)*exp (1+κ⁻¹/2)*sqrt (π/(K⁻¹/2)))^k
  let v:=(k:ℝ)*(2*(sqrt (2*π))⁻¹*w)
  let ω:=(k:ℝ)*σ^2/w^2
  let e:=sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*w))))
  E+(E*v+ω+sqrt ((m.factorial:ℝ)*P0^2)*(e+ω))/F

set_option maxHeartbeats 1500000 in
/-- Relative unsmoothed projected probability error for the literal iid
population and the original finite signed word polynomial. Every low-
and high-frequency input of Fourier inversion is proved from the row,
moments, signed coordinate selection, and the Cramér and covariance gaps. -/
theorem retained_projection {q M C B E κ K Kχ b ρ₀ ρ c:ℝ}
    (hq:3≤q) (m0:0≤M) (C1:1≤C) (E0:0≤E) (B0:8*(2*E+3)≤B)
    (hκ:0<κ) (hK:0<K) (K0:0≤Kχ) (hb:0<b) (hρ₀:0≤ρ₀) (hρ:ρ<1) (gap:ρ₀<ρ)
    (cp:0<c) (ca:2*c≤(1-ρ^2)/8) (cb:2*c*b^2≤(1-ρ^2)/8) (dc:4*c≤κ) (s:ℕ) (hs:2≤s)
    (χ χ' χ'':ℝ→ℝ) (χ1:∀y,HasDerivAt χ (χ' y) y) (χ2:∀y,HasDerivAt χ' (χ'' y) y)
    (χ3:Continuous χ'') (sz:∀y,|χ y|≤Kχ ∧ |χ' y|≤Kχ ∧ |χ'' y|≤Kχ)
    (off:∀y, y ∉ Set.Icc (-2:ℝ) 2→χ y=0 ∧ χ' y=0 ∧ χ'' y=0)
    (loc:∀y,|y|≤1→χ y=1) (χb:∀y,|χ y|≤1) :
    ∀ᶠ d:ℝ in atTop,∀ {k p n dim:ℕ} (P:RowLaw p) (I:Finset (Fin p))
    (j:Fin k→Fin p) (sgn t:Vec k) (A L V:Matrix (Fin k) (Fin k) ℝ) (sym:Bool) (strict:Fin k→Bool)
    (h w σ l:ℝ),
    let hrow:ℝ:=(sqrt n)⁻¹
    let D:=loadingN j sgn hrow
    let Q:=loadingS j hrow
    let R:=loadedCovariance P I D n
    let m:=physicalCap B d
    let τ:=(d*paperX n p)⁻¹
    let u:=(ell p*d^(5/4:ℝ))⁻¹
    let C':=tubeConstant C κ
    let P0:=8*exp ((C'*C'*(1+C')+C')*C')
    let ε:=exp (-E*d)
    let μ:=(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).map (sampleCap I D (affineLoads Q t) Q t τ u χ)
    let cs:=loadedMomentTerms P I D Q n m τ
    let G:=gaussianBoundary A (event strict t) 0
    0<n → 0<p → 0<k → Function.Injective j → (∀i,j i∈I) → (∀i,sgn i*sgn i=1) →
    I.Nonempty → I.card≤dim → momentBound P q M → standardRows P → projectedGap P dim b ρ₀ →
    (sym=true → q≤4 ∧ ∀i j l, (∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale n p q≤exp (1-d) → (sym=false → (wScale n p)^s≤exp (1-d)) →
    (I.card:ℝ)≤C*d → (k:ℝ)≤C*d → 0≤h → h≤C*sqrt (ell p)*sqrt d → (∀i,|t i|≤h) →
    A*A.transpose=R → L*A=1 → A*L=1 → (∀i,R i i=1) → (∀i j,R i j=R j i) →
    (∀x,κ*(∑i,(x i)^2)≤GaussianOrthant.bil R x x) → (∀x,GaussianOrthant.bil R x x≤K*(∑i,(x i)^2)) →
    V*(A*A.transpose)=1 → 0<l → (∀x:Vec k,l*qsize x≤GaussianOrthant.bil V x x) →
    0<w → w≤1 → 0<σ → σ≤1 → d^2≤n →
    |μ.real (event strict t)-(cs.map (fun z=>z.1*evalWord (gaussianBoundary A (faceSet Finset.univ (1:Vec k) t)) z.2 0)).sum| ≤
    projectedRelativeCost k n m κ K h w σ c d ε P0*G := by
  let C':=tubeConstant C κ
  have CC:C≤C':=by unfold C' tubeConstant;linarith only [sq_nonneg (1+κ⁻¹)]
  have C'1:=C1.trans CC
  have mχ:Measurable χ:=(continuous_iff_continuousAt.mpr (fun y=>(χ1 y).continuousAt)).measurable
  have Bp:0<B:=by linarith
  filter_upwards [retained_low_bands hq m0 C1 E0 B0 hκ s hs,retained_transfer_budget hq m0 C'1 gap,
    retained_sampling_bands hq m0 C'1 K0 hb cp.le ca cb s hs,
    retained_disk_radii Bp C1,eventually_ge_atTop (1:ℝ)] with d low tau samp rr d1
  intro k p n dim P I j sgn t A L V sym strict h w σ l hrow D Q R m τ u C'0 P0 ε μ cs G hn hp hk
    inj mem sg nI idim mom std Cramer zero tail cubic ic kc h0 hB ht fac ba ab ri rs lo hi vi lp vl wp w1 sigp sig1 dn
  have sg' (i:Fin k):|sgn i|≤1:=abs_le_of_sq_le_sq (by rw [pow_two,sg];norm_num) (by norm_num)
  have zp : 0<ε:=exp_pos _
  have p0:0≤P0:=by dsimp [P0];positivity
  have d0:0≤d:=by linarith
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  obtain ⟨_,_,u0,u4,_⟩:=rr k (ell p) el kc
  have tp:0<τ:=by dsimp [τ,paperX]; positivity
  let H:=max P0 (2*capCost^k)
  have HH:2*capCost^k≤H:=le_max_right ..
  have H0:0≤H:=p0.trans (le_max_left ..)
  have H1:P0≤H:=le_max_left ..
  have kk:=mul_le_mul_of_nonneg_right CC d0
  have hB':h≤C'*sqrt (ell p)*sqrt d:=hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right CC (sqrt_nonneg _)) (sqrt_nonneg _))
  obtain ⟨punit,lower⟩:=low P I j sgn t A L sym χ h w σ hn hp hk nI mom std zero tail cubic ic kc
    sg' fac ba ab lo h0 hB ht wp.le w1 mχ loc χb (fun y v=>(off y v).1)
  have ret:=literal_projection_relative (m:=m) P I nI idim mom (by linarith) tp hb hρ₀ hρ Cramer
    D Q t χ χ' χ'' χ1 χ2 χ3 u0 (by linarith only [u4]) K0 sz off A L R ba ab fac ri rs
    hκ hK sigp sig1 wp h0 cp zp.le H0 p0 H1 (show 0<(1:ℝ) by norm_num) le_rfl dn dc
    lo hi strict ht V vi lp vl punit (by
      intro a ha
      exact tau I j sgn a t h hn hp tail (ic.trans kk) (kc.trans kk) h0 hB' ht sg'
        (ha.trans (tube_tilt_budget hk h0 wp.le w1 hκ C1).1)) (by
      intro a ha
      obtain ⟨b1,b2,b3⟩:=lower a ha
      have aa:=ha.trans (tube_tilt_budget hk h0 wp.le w1 hκ C1).1
      have allξ (v:Vec k) := samp P I j sgn a (σ⁻¹ • v) t sym h hn hp inj mem sg nI mom std
        zero tail cubic (ic.trans kk) (kc.trans kk) h0 hB' ht aa
      have energy' (v:Vec k):(∑i,((σ⁻¹ • v) i)^2)=energy σ v:=by simp [energy,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
      refine ⟨b1,b2,b3,?_,?_⟩
      · intro v hv
        have x:=(allξ v).1 ((energy' v).trans_le hv); rw [energy' v] at x
        apply x.trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HH (exp_pos _).le) (exp_pos _).le
      · intro v _
        have x:=(allξ v).2;rw [energy' v] at x
        apply x.trans
        have E0:0≤energy σ v:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left HH (exp_pos _).le) (by positivity)) (exp_pos _).le)
  simpa only [projectedRelativeCost,one_pow,div_one] using ret
end SelfNormalized.CutProjection
end
end
