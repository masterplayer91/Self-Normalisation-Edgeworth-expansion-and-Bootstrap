import FittedPhysicalAgreement
import PhysicalChartDomain
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeTensorMoments CubeDensityChart OrdinaryCLT EmpiricalCube EmpiricalOrdinary EmpiricalReservoir
open EmpiricalPrice (cubeParent spectralClass spectralClass_compact)
open PolynomialBandShift (Frame)
open EmpiricalGaussian EmpiricalTwoBands

theorem domain_raw_scales {n p}[NeZero n](x:Rows n p){h D:ℝ}(g:fitDomain D x)(sc:(n:ℝ)*h^2=1):
    (∀i,0 < inSample x i i) ∧ ∀i,0<V₂ h x i i ∧ sqrt (V₂ h x i i)≤3:=by
  have ip(i):0 < inSample x i i:=by
    by_contra! le;have eq:varianceScale x i=0:=by simp [varianceScale,sqrt_eq_zero_of_nonpos le]
    have v:1/2≤varianceScale x i:=(g.1.2 i).1;rw [eq] at v;norm_num at v
  refine ⟨ip,?_⟩;intro i
  have np:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  have h2:h^2=(n:ℝ)⁻¹:=by field_simp;linarith only [sc]
  have eq:V₂ h x i i=sampleRawGram x i i:=by simp [V₂,sampleRawGram,h2]
  have dj:=congrFun (congrFun (sample_centering x 0) i) i
  change sampleRawGram x i i-EmpiricalMoments.fittedMean x i*EmpiricalMoments.fittedMean x i=inSample x i i at dj
  have mag:|EmpiricalMoments.fittedMean x i|≤1:=(OrdinaryCLT.abs_coord _ _).trans g.1.1
  have up:sqrt (inSample x i i)≤2:=by
    have b:1/2≤(sqrt (inSample x i i))⁻¹:=(g.1.2 i).1
    rw [inv_eq_one_div,le_div_iff₀ (sqrt_pos.mpr (ip i))] at b;linarith only [b]
  have sq:inSample x i i≤4:=by
    have q:=pow_le_pow_left₀ (sqrt_nonneg _) up 2;rw [sq_sqrt (ip i).le] at q;norm_num at q;exact q
  rw [eq];constructor
  · nlinarith only [dj,ip i,sq_nonneg (EmpiricalMoments.fittedMean x i)]
  · apply (sqrt_le_iff).2;refine ⟨by norm_num,?_⟩
    nlinarith only [dj,sq,sq_le_sq' (abs_le.mp mag).1 (abs_le.mp mag).2]

/-- The only asserted equality on a row law is the algebraic tensor
identity of its signed coefficient. No quantiles or event comparison are
estimated as hypotheses. -/
def SignedFamilies {p:ℕ}(B:RankSymbol p)(flag:Bool)(c:Family0 p)(k:Family4 p)(g:Family33 p):Prop:=
  ∀(P:RowLaw p){M κ K a:ℝ},standardRows P→momentBound P 6 M→spectralBounds P κ K→0<κ→0<K→0<a→a<1→
    familySymbol c k g P a= -sectionTwoSymbol P a-(if flag then B P a else 0)

theorem observed_agreement_chosen (p:ℕ){k:ℕ}(F:Frame (p+1) k 4)(B:RankSymbol (p+1)){D κ K b ρ η W:ℝ}
    (dp:0<D)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ep:0<η)(eu:η≤1/2)(wp:0<W)
    {e u i I:ℝ}(i0:0 < i)(I0:0 < I)(child:ChosenPass F D b ρ i I e u)(raw:RawPrimitive F B (2*(D+1)) i I e u η)
    (flag:Bool)(c:Family0 (p+1))(k4:Family4 (p+1))(g:Family33 (p+1))(rep:SignedFamilies B flag c k4 g)
    (w:EV k×(ℝ×ℝ)→Vec (p+1)){O:Set (EV k×(ℝ×ℝ))}(op:IsOpen O)
    (inc:packedCoefficientClass F (spectralClass (p+1) κ K η 1) (1+sqrt k)⊆O)
    (agree:EqOn w (fun z=>qcalibratedWidth (scatterRadius (p+1)) (toScatter0 c) (toScatter4 k4) (toScatter33 g) (packedChart F z)) O):
    ∃U A C:ℝ,0<U ∧ 0<A ∧ 0<C ∧ ∀ᶠn:ℕ in atTop,∀[NeZero n](P:RowLaw (p+1))(M:ℝ),NativeClass F D κ K b ρ A n M P→
      ∃Z:Set (Rows n (p+1)),(Measure.pi (fun _:Fin n=>(P:Measure (Vec (p+1))))).real Z≤C*ratePrice n M ∧
      ∀a∈Icc η (1-η),∀x∉Z,∀s:ℝ,|s|≤W→let h:=(sqrt (n:ℝ))⁻¹
      chartWidthAgreement F w h (h,a) U (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B flag) a s) x:=by
  obtain ⟨A,C,ap,cp,rawAt⟩:=raw
  obtain ⟨G,H,gp,hp,pass⟩:=child A ap
  obtain ⟨J,jp,dom⟩:=observed_chart_domain F dp (spectralClass_compact ..) op inc
  obtain ⟨L,lp,mk⟩:=native_fitted_width_agreement p (half_pos ep) (by linarith only [eu]) i0 I0
  let Cd:=64*C+W
  have cd:0<Cd:=by dsimp [Cd];positivity
  obtain ⟨δ,dp',gate⟩:=sixth_rank_gate ep cd.le
  let C':=H+J+(1+(p+1:ℕ):ℝ)/δ
  refine ⟨3*L*W,G,C',by positivity,gp,by dsimp only [C'];positivity,?_⟩
  filter_upwards [pass,dom,rawAt] with n ppass use sym
  intro _ P M base
  have spec:=scatter_cov_spectrum P base.spectrum
  have sy:(Matrix.of (correl P)).transpose=Matrix.of (correl P):=by ext i j;dsimp [correl];simp_rw [mul_comm]
  have fac:canonicalFactor P*(canonicalFactor P).transpose=correl P:=
    EmpiricalPrice.gram_factorOf _ (EmpiricalPrice.ps_of_spectrum _ sy kp.le spec)
  obtain ⟨Y,yb,cont⟩:=use P base.nonnegative base.unit base.moment base.support (canonicalFactor P) fac
  obtain ⟨Z,zb,inherit⟩:=ppass P M κ K base
  let E:=(Z∪Y)∪{x:Rows n (p+1)|δ≤sixthPrice x}
  refine ⟨E,?_,?_⟩
  · have tail:=sixthPrice_tail (n:=n) P base.moment dp'
    have b:= (measureReal_union_le (μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec (p+1))))) (Z∪Y) _).trans
      (add_le_add ((measureReal_union_le ..).trans (add_le_add zb yb)) tail)
    have pp:0≤((p+1:ℕ):ℝ):=by positivity
    have mc:1+((p+1:ℕ):ℝ)*M≤(1+(p+1:ℕ):ℝ)*(1+M):=by nlinarith only [base.nonnegative,pp]
    have price:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right mc dp'.le) (sq_nonneg (n:ℝ))
    apply b.trans
    unfold ratePrice C'
    convert add_le_add_left price (H*((1+M)/(n:ℝ)^2)+J*(1+M)/(n:ℝ)^2) using 1 <;>ring
  intro a ac x xe s sw h
  have nf:=not_or.mp xe
  obtain ⟨zx,yx⟩:=not_or.mp nf.1
  obtain ⟨coord,childx⟩:=inherit x zx
  have a1:|a|≤1:=by rw [abs_of_pos (ep.trans_le ac.1)];linarith only [ep,ac.2]
  have sa:(canonicalFactor P*(canonicalFactor P).transpose,a)∈spectralClass (p+1) κ K η 1:=by
    rw [fac];exact center_spectral_class P base.unit (RowCoefficient.cubicMomentBound P (by norm_num) base.moment) base.spectrum ep ac
  have inside:=cont x yx a a1 sa
  have hpass:=sym (cubeParent x) (rowSixth x) childx
  have A₁:=scaled_fit_chart x cp.le (show 64*C≤Cd by dsimp [Cd];linarith only [wp]) sectionTwoSymbol hpass.2.1
  have B₁:=scaled_fit_chart x cp.le (show 64*C≤Cd by dsimp [Cd];linarith only [wp]) B hpass.2.2
  have ac':a∈Icc (η/2) (1-η/2):=⟨by linarith only [ac.1,ep],by linarith only [ac.2,ep]⟩
  have lim:=gate _ (sixthPrice_pos x).le (le_of_not_ge nf.2)
  have ub:=lim.1.trans (min_le_right ..)
  have A₂:|seenSymbol sectionTwoSymbol x a|≤η/16:=(A₁.size a ac').trans ub
  have B₂:|phaseSymbol B flag x a|≤η/16:=by
    cases flag
    · simp only [phaseSymbol,Bool.false_eq_true,if_false,abs_zero];positivity
    · exact (B₁.size a ac').trans ub
  have J:|s*sixthPrice x|≤η/16:=by
    rw [abs_mul,abs_of_nonneg (sixthPrice_pos x).le]
    apply (mul_le_mul_of_nonneg_right _ (sixthPrice_pos x).le).trans lim.2.1
    exact sw.trans (by dsimp [Cd];linarith only [cp])
  have nc:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr nc)
  have sc:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt nc.le,mul_inv_cancel₀ nc.ne']
  obtain ⟨pos,rawS⟩:=domain_raw_scales x coord sc
  apply mk F B flag c k4 g w x a s h 3 W sc h0 pos rawS childx.spectrum sw
  · exact ⟨by linarith only [ac.1,(abs_le.mp A₂).2,(abs_le.mp B₂).2,ep],by linarith only [ac.2,(abs_le.mp A₂).1,(abs_le.mp B₂).1,ep]⟩
  · exact ⟨by linarith only [ac.1,(abs_le.mp A₂).2,(abs_le.mp B₂).2,(abs_le.mp J).1,ep],
       by linarith only [ac.2,(abs_le.mp A₂).1,(abs_le.mp B₂).1,(abs_le.mp J).2,ep]⟩
  · have z:=rep _ childx.unit childx.moment childx.spectrum i0 I0 (ep.trans_le ac.1) (by linarith only [ac.2,ep])
    unfold seenSymbol phaseSymbol; cases flag <;> simp only [Bool.false_eq_true,if_false,if_true,sub_zero,seenSymbol] at z ⊢ <;> rw [z] <;> ring
  · exact agree inside
theorem observed_agreement_class (p:ℕ){k:ℕ}(F:Frame (p+1) k 4)(B:RankSymbol (p+1)){D κ K b ρ η W:ℝ}
    (dp:0<D)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ep:0<η)(eu:η≤1/2)(wp:0<W)
    (raw:∀i I c u:ℝ,0 < i → 0 < I →0<c→0≤u→u<1→RawPrimitive F B (2*(D+1)) i I c u η)
    (flag:Bool)(c:Family0 (p+1))(k4:Family4 (p+1))(g:Family33 (p+1))(rep:SignedFamilies B flag c k4 g)
    (w:EV k×(ℝ×ℝ)→Vec (p+1)){O:Set (EV k×(ℝ×ℝ))}(op:IsOpen O)
    (inc:packedCoefficientClass F (spectralClass (p+1) κ K η 1) (1+sqrt k)⊆O)
    (agree:EqOn w (fun z=>qcalibratedWidth (scatterRadius (p+1)) (toScatter0 c) (toScatter4 k4) (toScatter33 g) (packedChart F z)) O):
    ∃U A C:ℝ,0<U ∧ 0<A ∧ 0<C ∧ ∀ᶠn:ℕ in atTop,∀[NeZero n](P:RowLaw (p+1))(M:ℝ),NativeClass F D κ K b ρ A n M P→
      ∃Z:Set (Rows n (p+1)),(Measure.pi (fun _:Fin n=>(P:Measure (Vec (p+1))))).real Z≤C*ratePrice n M ∧
      ∀a∈Icc η (1-η),∀x∉Z,∀s:ℝ,|s|≤W→let h:=(sqrt (n:ℝ))⁻¹
      chartWidthAgreement F w h (h,a) U (physicalRankEvent (seenSymbol sectionTwoSymbol) (phaseSymbol B flag) a s) x:=by
  obtain ⟨e,u,i,I,e0,u0,u1,i0,I0,child⟩:=inherit_native F dp bp r0 r1
  exact observed_agreement_chosen p F B dp kp Kp bp r0 r1 ep eu wp i0 I0 child (raw i I e u i0 I0 e0 u0 u1) flag c k4 g rep w op inc agree

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.observed_agreement_class
