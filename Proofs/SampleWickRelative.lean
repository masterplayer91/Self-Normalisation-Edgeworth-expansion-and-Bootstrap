import SampleRelative
import WickEnvelope
import TiltIntegrable
section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier
open SelfNormalized.ProjectionDisk SelfNormalized.ShiftedInversion SelfNormalized.ProjectedSandwich
open SelfNormalized.WildFourier SelfNormalized.GaussianSymbols

set_option maxHeartbeats 1500000 in
/-- The inversion comparison specialized to the actual clipped observation and
to the Wick density of a given finite signed polynomial. All integrability,
signed spectral damping, and L² boundary costs are proved from a local
polynomial bound. No independent hypotheses about a signed distribution or
about the high-frequency empirical characteristic function are imposed. -/
theorem wick_projection_relative {p n k m dim nt : ℕ} (P : RowLaw p)
    (I : Finset (Fin p)) (hI : I.Nonempty) (hk : I.card ≤ dim)
    {q M τ b ρ₀ ρ : ℝ} (hmo : momentBound P q M) (hq : 2 ≤ q) (htau : 0 < τ)
    (hb : 0 < b) (hρ₀ : 0 ≤ ρ₀) (hρ : ρ < 1) (hC : projectedGap P dim b ρ₀)
    (B C Q : Fin k → Fin p → ℝ) (tcap : Vec k) {bcap Kχ : ℝ}
    (χ χ' χ'' : ℝ → ℝ) (c1 : ∀ y, HasDerivAt χ (χ' y) y)
    (c2 : ∀ y, HasDerivAt χ' (χ'' y) y) (c3 : Continuous χ'')
    (hbc : 0 < bcap) (bc : bcap ≤ 1/4) (hKχ : 0 ≤ Kχ)
    (sz : ∀ y, |χ y| ≤ Kχ ∧ |χ' y| ≤ Kχ ∧ |χ'' y| ≤ Kχ)
    (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0 ∧ χ' y = 0 ∧ χ'' y = 0)
    (A L R : Matrix (Fin k) (Fin k) ℝ) (inv:L*A=1) (fac:A*A.transpose=R) (diag:∀i,R i i=1)
    (rs:∀i j,R i j=R j i) {κ K σ h d c D ε H P0 r0:ℝ}
    (hκ:0<κ) (hK:0<K) (hs:0<σ) (hσ:σ≤1) (hd:0<d) (hh:0≤h) (hc:0<c)
    (he:0≤ε) (hH:0≤H) (hP0:0≤P0) (p0h:P0≤H) (hr:0<r0) (hr1:r0≤1) (hDn:D^2 ≤ n) (dc:4*c≤κ)
    (lo:∀z,κ*(∑i,(z i)^2)≤GaussianOrthant.bil R z z)
    (hi:∀z,GaussianOrthant.bil R z z≤K*(∑i,(z i)^2))
    (s:Fin k→Bool) (t:Vec k) (ht:∀i,|t i|≤h) (coef:Fin nt→ℝ)
    (e:Fin nt→Fin k→ℕ) (uniq:Function.Injective e) (deg:∀ i,(∑j,e i j)≤m)
    (poly0:∀ z:Fin k→ℂ,(∀j,‖z j‖≤r0) →
      ‖ordinaryPolynomial (fun i=>(coef i:ℂ)) e z‖≤P0) :
    let g:=fun y=>wickScore coef e (L.mulVec y)
    let coeff:=fun i=>(coef i:ℂ)
    let J:=((m+1:ℕ):ℝ)*P0
    let μ := (Measure.pi (fun _ : Fin n => (P:Measure (Vec p)))).map (sampleCap I B C Q tcap τ bcap χ)
    let G:=factorLaw A
    let f:=Specification.gaussianBoundary A (event s t) 0
    let rad:=2*((κ⁻¹/κ)*((k:ℝ)*(h+d)^2)+(k:ℝ))
    let T (a z:Vec k):=transform μ (fun _=>1) id a (σ⁻¹ • z)
    let poly (a z:Vec k):=ordinaryPolynomial coeff e (whiteZ A a (σ⁻¹ • z))
    let S (a z:Vec k):=poly a z * Complex.exp ((∑ j,(whiteZ A a (σ⁻¹ • z) j)^2)/2)
    let Z (a:Vec k):=exp (GaussianOrthant.bil R a a/2)
    let N (a z:Vec k):=sampleCapEnvelope P n I B C tcap a (σ⁻¹ • z) τ bcap Kχ b ρ
    let F:=exp (-(κ⁻¹*((k:ℝ)*(h+1)^2))/2)/(sqrt (π/(K⁻¹/2)))^k
    let W:=frequencyCost k (max m k) σ c D n ((H+1)*ε) (H+J) H
    let E:=W*exp (σ^2*rad/2)*(2*exp (K/2)*exp (1+κ⁻¹/2)*sqrt (π/(K⁻¹/2)))^k
    let v:=(k:ℝ)*(2*(sqrt (2*π))⁻¹*d)
    let ω:=(k:ℝ)*σ^2/d^2
    let e_:=sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))))
    let normG:=sqrt ((m.factorial:ℝ)*P0^2/(r0^m)^2)
    (∀ a,(∑ i,(a i)^2)≤rad →
       ρ₀ + 2*exp (2*exponentBound I τ (arraySource a B) (arraySource a C))*
         firstMomentBound I M (arraySource a B) (arraySource a C) + 2*(I.card*(M/τ^q)) ≤ ρ) →
    (∀ a,(∑i,(a i)^2)≤rad →
      (∀ z, energy σ z≤D^2 → ‖T a z-S a z‖ ≤ Z a*ε^2) ∧
      (∀ z, energy σ z≤D^2 → ‖poly a z‖≤P0) ∧
      (∀ v : Vec k, (∑ j,(v j)^2)=1 → ∀ w : ℂ, ‖w‖=1 →
        ‖ordinaryPolynomial coeff e (fun j=>(whiteReal A a j:ℂ)+((whiteReal A v j:ℂ)*Complex.I)*w)‖≤P0) ∧
      (∀ z, energy σ z≤D^2 →
        N a z ≤ Z a*H*exp (-(2*c)*min (energy σ z) n)) ∧
      (∀ z, D^2<energy σ z →
        N a z ≤ Z a*H*(1+energy σ z)^k*exp (-c*min (energy σ z) n))) →
    |μ.real (event s t)-∫x in event s t,g x ∂G| ≤
       (E+(E*v+ω+normG*(e_+ω))/F)*f := by
  intro g coeff J μ G f rad T poly S Z N F W E v ω e_ normG budget bands
  obtain ⟨gm,gl,gib⟩:=correlated_wick_energy A L inv coef e uniq deg hr hr1 hP0 poly0
  have j0 : 0≤J := by dsimp [J];positivity
  have gmχ : Measurable χ := (continuous_iff_continuousAt.mpr (fun y=>(c1 y).continuousAt)).measurable
  letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (P:Measure (Vec p)))) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ _ (fun _ => inferInstanceAs (IsProbabilityMeasure (P:Measure (Vec p))))
  have sig (a z : Vec k) : transform G g id a (σ⁻¹ • z)=S a z :=
    correlated_wick_transform A L inv coef e a (σ⁻¹ • z)
  have ez (z : Vec k) : ∑ i,((σ⁻¹ • z) i)^2=energy σ z := by
    simp only [energy,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have aux := sampleCap_relative (m:=m) P I hI hk hmo hq htau hb hρ₀ hρ hC B C Q tcap
    χ χ' χ'' c1 c2 c3 hbc bc hKχ sz off A R fac diag rs hκ hK hs hσ hd hh hc he hH j0 hDn
    lo hi s t ht g gm gl budget (by
      intro a ha
      obtain ⟨low,inner,line,Nin,Nout⟩:=bands a ha
      refine ⟨sampleCap_integrable_tilt _ I B C Q tcap a htau.le bcap Kχ χ gmχ (fun y=>(sz y).1),
        gaussian_signed_tilt_integrable A a g gl,fun z hz=>by change ‖T a z-transform G g id a (σ⁻¹ • z)‖≤_; rw [sig a z]; exact low z hz,?_,Nout,?_⟩
      · intro z hz
        have ic:=inner z hz
        have u0 : 0≤energy σ z := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
        have quad:=lo (σ⁻¹ • z);rw [ez z] at quad
        have ex : exp (-GaussianOrthant.bil R (σ⁻¹ • z) (σ⁻¹ • z)/2) ≤
          exp (-(2*c)*min (energy σ z) n) := by
          apply exp_le_exp.mpr;rw [min_eq_left (hz.trans hDn)]
          nlinarith [mul_le_mul_of_nonneg_right dc u0]
        change N a z+‖transform G g id a (σ⁻¹ • z)‖ ≤ _
        rw [sig a z]
        have se : ‖S a z‖ ≤ Z a*H*exp (-(2*c)*min (energy σ z) n) := by
          change ‖poly a z * Complex.exp _‖≤_
          rw [norm_mul,white_gaussian_modulus A R fac]
          apply (mul_le_mul (ic.trans p0h) (mul_le_mul_of_nonneg_left ex (exp_pos _).le)
            (by positivity) hH).trans_eq
          dsimp only [Z];ring
        have w:=add_le_add (Nin z hz) se
        change N a z+‖S a z‖≤_
        nlinarith only [w]
      · intro z hz
        let y:=σ⁻¹ • z
        let r:=sqrt (energy σ z)
        have r2 : r^2=energy σ z := Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
        have rp : 0<r := sqrt_pos.mpr ((sq_nonneg D).trans_lt hz)
        let dir:=fun i=>y i/r
        have dunit : (∑ j,(dir j)^2)=1 := by
          simp only [dir,div_pow,←Finset.sum_div,y,ez,r2]
          exact div_self (ne_of_gt ((sq_nonneg D).trans_lt hz))
        have eq : (fun i=>r*dir i)=y := by funext i; dsimp [dir];field_simp
        have ext:=correlated_wick_exterior A L R inv fac coef e deg a dir r κ P0 hP0 lo (line dir dunit)
        dsimp only at ext;rw [eq] at ext
        have rs (i : Fin k) : r*dir i=y i := congrFun eq i
        simp_rw [rs] at ext
        have mc : max 1 |r| ≤ 1+energy σ z := by
          rw [abs_of_pos rp];apply max_le
          · nlinarith only [sq_nonneg r,r2]
          · nlinarith only [sq_nonneg (r-1/2),r2]
        have pw:=pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) mc m
        have e0 : 0≤energy σ z := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
        have ex : exp (-κ*(∑i,(y i)^2)/2)≤exp (-c*energy σ z) := by
          rw [show (∑i,(y i)^2)=energy σ z from ez z]
          apply exp_le_exp.mpr;nlinarith only [mul_le_mul_of_nonneg_right dc e0,mul_nonneg hc.le e0]
        apply ext.trans
        change Z a*(J*(max 1 |r|)^m)*_≤Z a*J*(1+energy σ z)^m*_
        rw [←mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left pw (mul_nonneg (exp_pos _).le j0)) ex (exp_pos _).le (by positivity))
  apply aux.trans
  have cp : 0≤e_+ω := by dsimp [e_,ω];positivity
  have floor : 0≤F := by dsimp [F];positivity
  have sf : 0≤f := ENNReal.toReal_nonneg
  apply mul_le_mul_of_nonneg_right _ sf
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ floor
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt gib) cp
end SelfNormalized.CutProjection
end
end
