import NestedFrameWindow
import UpperGaussianPrices
import OneSidedProgram
import OrdinaryFittedTaylor
open MeasureTheory Real Finset Set Filter
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalGaussian EmpiricalCube EmpiricalEndpoint EmpiricalReservoir OrdinaryCLT
open PolynomialBandShift (Frame band)
open TrueBoundedComponent EmpiricalMoments GrowingGaussian

theorem raw_trial_index_law {Ω:Type*}[MeasurableSpace Ω]{p n:ℕ}(μ:Measure Ω)(X:Ω→Vec p)
    (mx:Measurable X)(z:ℝ):
    let h:=(sqrt (n:ℝ))⁻¹;let v:Vec p:=fun _=>z;let Y:=rawScore X v h
    (transformedLaw (n:=n) μ Y).real (lowerEvent (fun _=>false) v)=
      (Measure.pi (fun _:Fin n=>μ)).real (upperAffineSet h z X):=by
  intro h v Y
  have ymeas:Measurable Y:=by
    apply measurable_pi_lambda;intro j
    change Measurable (fun x=>1*X x j-h*(v j/2)*((X x j)^2-1))
    fun_prop
  have eq:(normalizedSum (n:=n) Y) ⁻¹' lowerEvent (fun _=>false) v=upperAffineSet h z X:=by
    ext x;simp only [Set.mem_preimage,lowerEvent,upperAffineSet,Set.mem_setOf_eq,Bool.false_eq_true,if_false,normalizedSum,v,Y,h,upperAffineRow,rawScore,div_eq_inv_mul]
  unfold transformedLaw;rw [Measure.real,Measure.map_apply (normalizedSum_measurable _ ymeas) (lower_event_meas _ _),eq];rfl

theorem widen_raw_spectrum {p:ℕ}{A:M p}{κ K κ' K':ℝ}(s:spectrum A κ K)(lo:κ'≤κ)(hi:K≤K'):spectrum A κ' K':=by
  intro v
  have nn:0≤OperatorCylinder.qsize v:=sum_nonneg (fun i _=>sq_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_right lo nn).trans (s v).1,(s v).2.trans (mul_le_mul_of_nonneg_right hi nn)⟩

/-- Conditional raw cdf expansion on the full central quantile interval for
the actual standardized empirical parent. All comparison constants precede
the sample, its empirical fourth moment, and the quantile level. -/
theorem raw_native_upper_cdf (p q:ℕ)(F:Frame (p+1) q 3){κ K η b ρ:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃G C δ:ℝ,0<G ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](x:Rows n (p+1)),
      LevelFit F x κ K b (G*maxFreq n (p+1)) ρ→parentPrice (p+1) n (rowFourth x)≤δ→
      ∀a∈Icc η (1-η),
      |(Measure.pi (fun _:Fin n=>(cubeParent x:Measure (Vec (p+1))))).real
        {y|maximum .upper y≤upperScatterRadius (correl (cubeParent x),a)}-
        (a+rawCubic (parentFit (n:=n) (cubeParent x) a))|≤C*parentPrice (p+1) n (rowFourth x):=by
  obtain ⟨T,tp,crange⟩:=critical_range p ep eu
  let V:=2+2*((p+1:ℕ):ℝ)
  have Vp:0<V:=by dsimp [V];positivity
  obtain ⟨s,⟨Q⟩⟩:=PolynomialBandShift.frame_exists (p+1) 2
  obtain ⟨C₁,c1,first⟩:=fixed_upper_affine (p+1) (B:=5) (M:=V) (U:=1) (κ:=κ) (K:=K) tp.le bp r0 r1
  obtain ⟨A,C₂,lo,hi,ap,c2,lp,hiP,second⟩:=raw_native_score_law (p+1) (B:=5) tp.le (by norm_num) bp r0 r1
  let G:=max 2 A
  have gp:0<G:=lt_of_lt_of_le (by norm_num:0<(2:ℝ)) (le_max_left ..)
  let k':=min κ lo;let K':=max K hi
  have kl:0<k':=lt_min kp lp;have ku:0<K':=Kp.trans_le (le_max_left ..)
  obtain ⟨d,J,dp,jp,third⟩:=raw_signed_gaussian_price_uniform p (M:=max 1 T) (U:=5) kl ku ep eu Vp tp.le
  refine ⟨G,8*(C₁+C₂+J),d/8,gp,by positivity,by positivity,?_⟩
  filter_upwards [first,second] with n f s
  intro inst x fit sm a ha
  let P:=cubeParent x;let μ:Measure (Vec (p+1)):=P
  letI:IsProbabilityMeasure μ:=P.2
  let h:=(sqrt (n:ℝ))⁻¹
  let X:=capRow (p:=p+1) (4*sqrt (n:ℝ))
  let r:=fun y=>1+‖X y‖
  let ε:=parentPrice (p+1) n (rowFourth x)
  let β:=8*ε
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have bsmall:β≤d:=by change ε≤d/8 at sm;dsimp only [β];linarith only [sm]
  obtain ⟨A₀,native⟩:=fitted_cubic_source kp fit
  have nm:NativeInputs (n:=n) P F X A₀ 5 b (G*maxFreq n (p+1)) ρ κ K β:=by
    convert native using 1;unfold β ε parentPrice;ring
  have nm':NativeInputs (n:=n) P F X A₀ 5 b (A*maxFreq n (p+1)) ρ κ K β:=
    {nm with window:=fun t ht=>nm.window t ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by dsimp [maxFreq];positivity))⟩}
  let R:Entries (p+1):=gram A₀
  have gramP:gram A₀=correl P:=nm.factor
  have rP:R=correl P:=congrArg (fun S:M (p+1)=>fun i j=>S i j) gramP
  have diag(i):R i i=1:=nm.diag i
  have sp:spectrum (gram A₀) κ K:=gramP ▸ scatter_cov_spectrum P fit.spectral
  have reg:(correl P,a)∈spectralClass (p+1) κ K η 1:=
    center_spectral_class P fit.standard (three_of_four P fit.moment) fit.spectral ep ha
  have rNorm:‖R‖≤1:=by rw [rP];exact (norm_fst_le (correl P,a)).trans reg.1
  let z:=upperScatterRadius (R,a)
  let y:Vec (p+1):=fun _=>z
  have gcrit:z=critical A₀ false a:=by
    have dg(i):0<R i i:=by simp [diag]
    have id:CubeDensityChart.corrEntries R=R:=by funext i j;simp [CubeDensityChart.corrEntries,standardized,diag]
    have gc:gram A₀=Matrix.of (CubeDensityChart.corrEntries R):=by rw [id];rfl
    exact (scatterRadius_smooth 1 (by decide) A₀ R dg gc kp Kp sp ep eu ha).2
  have target:diagonalCdf A₀ false z=a:=(rank_reference_facts A₀ R rfl diag kp Kp sp ep eu ha).1
  have zt:|z|≤T:=by rw [gcrit] at target ⊢;exact crange A₀ diag a ha target
  have yn:‖y‖≤T:=(pi_norm_le_iff_of_nonneg tp.le).2 (fun _=>zt)
  have raw:=native_raw_trial P F Q X A₀ (le_max_left 2 A) nm rNorm
  have firstError:=f μ X r A₀ Q raw z zt
  obtain ⟨D,facD,spD,sd⟩:=s P F X A₀ (by decide) nm' y yn
  have signedError:=sd y yn
  have cov:secondRow μ X=gram A₀:=by funext i j;exact nm.gram i j
  have rx(w):1≤r w ∧ ‖X w‖≤r w:=⟨(nm.envelope w).1,(nm.envelope w).2.2⟩
  have rm:Measurable r:=measurable_const.add nm.measurable.norm
  have sa:=widen_raw_spectrum sp (min_le_left κ lo) (le_max_left K hi)
  have sd:=widen_raw_spectrum spD (min_le_right κ lo) (le_max_right K hi)
  have rz:‖(R,z)‖≤max 1 T:=max_le ((rNorm).trans (le_max_left ..)) (zt.trans (le_max_right ..))
  have gaussian:=third μ X r nm.measurable rm hp rx (fun w=>(nm.envelope w).2.1)
    nm.second nm.fourth bsmall nm.centered A₀ D cov diag sa sd a ha rz zt facD.symm
  have m3:thirdRow μ X=parentThird P:=by
    funext i j k
    have v:=integral_map (μ:=μ) nm.measurable.aemeasurable
      (show Measurable (fun u:Vec (p+1)=>u i*u j*u k) by fun_prop).aestronglyMeasurable
    rw [nm.law] at v
    exact v.symm
  have mm:MeasurePreserving (fun w:Rows n (p+1)=>fun i=>X (w i)) (Measure.pi fun _:Fin n=>μ) (Measure.pi fun _:Fin n=>μ):=by
    apply measurePreserving_pi;intro i;exact ⟨nm.measurable,nm.law⟩
  have mx:MeasurableSet {w:Rows n (p+1)|maximum .upper w≤z}:=measurableSet_le (EmpiricalRankEvents.maximum_measurable .upper) measurable_const
  have e1:(Measure.pi fun _:Fin n=>μ).real {w|maximum .upper (fun i=>X (w i))≤z}=
      (Measure.pi fun _:Fin n=>μ).real {w|maximum .upper w≤z}:=congrArg ENNReal.toReal (mm.measure_preimage mx.nullMeasurableSet)
  have e2:=raw_trial_index_law (n:=n) μ X nm.measurable z
  let Ω:=Measure.pi (fun _:Fin n=>μ)
  let H:=Ω.real {w|maximum .upper w≤z}
  let N:=Ω.real (upperAffineSet h z X)
  let E:=signedCorner D y (h • thirdRow μ (rawScore X y h))
  let c:=rawCubic ((R,a),h • parentThird P)
  change |_-N|≤C₁*β at firstError
  rw [e1] at firstError
  change |(transformedLaw (n:=n) μ (rawScore X y h)).real (lowerEvent (fun _=>false) y)-E|≤C₂*β at signedError
  rw [e2] at signedError
  change |E-a-rawCubic ((R,a),h • thirdRow μ X)|≤J*β at gaussian
  rw [m3] at gaussian
  have result:|H-(a+c)|≤8*(C₁+C₂+J)*ε:=by
    have b1:=abs_le.mp (show |H-N|≤C₁*β from firstError)
    have b2:=abs_le.mp (show |N-E|≤C₂*β from signedError)
    have b3:=abs_le.mp (show |E-a-c|≤J*β from gaussian)
    dsimp only [β] at b1 b2 b3
    rw [abs_le];constructor <;>linarith only [b1.1,b1.2,b2.1,b2.2,b3.1,b3.2]
  dsimp only [H,c,Ω,z,y] at result
  rw [rP] at result
  exact result
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.raw_native_upper_cdf
