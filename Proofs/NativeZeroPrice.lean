import AnalyticWidth
import AdmissibleNuisance
open MeasureTheory Real Set Finset Filter Metric
open scoped BigOperators ContDiff Classical Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments EmpiricalReservoir EmpiricalOrdinary EmpiricalGaussian
open BootstrapInterpolation GaussianReference
open EmpiricalPrice (spectralClass spectralClass_compact factorOf)
open PolynomialBandShift (Frame)
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

theorem spectral_packed_anchor {p k:ℕ}[NeZero p](F:Frame p k 4)(s:RankGeometry){η:ℝ}(ep:0<η){z:Entries p×ℝ}
    (hz:z∈spectralClass p s.lower s.upper η 1):
    (packedScatter F z.1,(0:ℝ),z.2)∈packedCoefficientClass F (spectralClass p s.lower s.upper η 1) (1+sqrt k):=by
  let A:=factorOf (Matrix.of z.1)
  have fac:A*A.transpose=Matrix.of z.1:=(spectral_gram_data s.lower_pos s.upper_pos ep hz).1
  have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact hz.2.2.2.1 i
  have norm:=packed_gram_bound F A dg
  rw [fac] at norm
  have av:|z.2|≤1:=by rw [abs_of_pos (ep.trans_le hz.2.1.1)];linarith only [ep,hz.2.1.2]
  constructor
  · apply mem_closedBall_zero_iff.mpr
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_le_iff]
    exact ⟨norm.trans (by linarith),by positivity,av.trans (by linarith only [sqrt_nonneg (k:ℝ)])⟩
  · refine ⟨z,hz,?_⟩
    have a:=packed_anchor_gather F A
    rw [fac] at a
    change (((0,z.1,0,0),(0:ℝ)),z.2)= ((gatherData F (packedScatter F z.1),(0:ℝ)),z.2)
    change gatherData F (packedScatter F z.1)=(0,z.1,0,0) at a
    rw [a]

theorem AnalyticWidth.scalar_eq {p k:ℕ}{F:Frame p k 4}{s:RankGeometry}{η:ℝ}{flag:Bool}(χ:AnalyticWidth F s η flag)
    {z:Entries p×ℝ}(hz:z∈spectralClass p s.lower s.upper η 1):
    (χ.f z).1=levelFamily0 p flag z:=by
  have same:=congrArg Prod.fst (χ.agrees_f (χ.class_in_V hz))
  change (χ.f z).1=levelFamily0 p flag (corState z) at same
  have e:corState z=z:=by
    refine Prod.ext ?_ rfl;ext i j;change z.1 i j/(sqrt (z.1 i i)*sqrt (z.1 j j))=z.1 i j
    rw [hz.2.2.2.1 i,hz.2.2.2.1 j];simp
  simpa only [e] using same

theorem AnalyticWidth.coefficient_smooth {p k:ℕ}{F:Frame p k 4}{s:RankGeometry}{η:ℝ}{flag:Bool}(χ:AnalyticWidth F s η flag):
    ContDiff ℝ 7 (fun z=>(χ.f z).1) ∧ (∀i,ContDiff ℝ 7 (fun z=>(χ.f z).2.1 i)) ∧
    (∀i j,ContDiff ℝ 7 (fun z=>(χ.f z).2.2 i j)):=by
  refine ⟨contDiff_fst.comp χ.smooth_f,?_,?_⟩
  · intro i;exact (contDiff_apply ℝ ℝ _).comp (contDiff_fst.comp (contDiff_snd.comp χ.smooth_f))
  · intro i j;exact (contDiff_apply ℝ ℝ _).comp ((contDiff_apply ℝ _ _).comp (contDiff_snd.comp (contDiff_snd.comp χ.smooth_f)))

/-- The true n-fold Gaussian reference, with the actual same-sample fitted
width, gives the canonical scalar bias plus the physical scalar level shift.
The n^{-2} bound is uniform over spectra, levels and empirical parents. -/
theorem native_fitted_zero_price (p:ℕ){k:ℕ}(F:Frame (p+1) k 4)(s:RankGeometry){η:ℝ}(ep:0<η)
    {flag:Bool}(χ:AnalyticWidth F s η flag):
    ∃J:ℝ,0≤J ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw (p+1)),standardRows P→spectralBounds P s.lower s.upper→
    ∀a∈Icc η (1-η),let h:=(sqrt (n:ℝ))⁻¹;let U:=positiveCube (faceCoordinates F) (widthOnState F χ.width.w h (h,a))
    ∀mu:MeasurableSet U,
    |((step (projectedNormal F h (canonicalFactor P) (referenceScatter F P h)))^[n] (indicatorTest U mu)).value 0-
      (a+(universalScalar (correl P,a)+levelFamily0 (p+1) flag (correl P,a))/(n:ℝ))|≤J/(n:ℝ)^2:=by
  let N:=nuisanceClass (p+1) s.lower s.upper η
  have nc:IsCompact N:=nuisance_class_compact s.lower_pos s.upper_pos ep
  have data (e)(he:e∈N):=nuisance_class_data s.lower_pos s.upper_pos ep he
  let q:=χ.q
  let c:Family0 (p+1):=fun v=>(χ.f v).1
  let k4:Family4 (p+1):=fun v=>(χ.f v).2.1
  let g:Family33 (p+1):=fun v=>(χ.f v).2.2
  have ge(e)(he:e∈N):q=ᶠ[𝓝 (e.1,e.2.2)]scatterRadius (p+1):=by
    filter_upwards [χ.open_V.mem_nhds (χ.class_in_V (data e he).1)] with t ht;exact χ.agrees_q ht
  have reg:=χ.coefficient_smooth
  obtain ⟨L,l0,tay⟩:=uniform_baseline_price s.lower_pos s.upper_pos (half_pos ep) χ.C q c k4 g N nc
    (fun e he=>(data e he).2.1) (fun e he=>(data e he).2.2.2.2.2.2) (fun e he=>⟨(data e he).2.2.2.1,(data e he).2.2.2.2.1⟩)
    (fun e _=>(χ.radius _).1) (fun e _=>(χ.radius _).2) ge (χ.smooth_q.of_le (by decide)) (reg.1.of_le (by decide))
    (fun i=>(reg.2.1 i).of_le (by decide)) (fun i j=>(reg.2.2 i j).of_le (by decide))
  obtain ⟨J,j0,bare⟩:=uniform_bare_column χ.C q N nc χ.smooth_q.continuous (fun e he=>(data e he).2.1)
    (fun e he=>(data e he).2.2.1) (fun e _=>(χ.radius _).1) (fun e _=>(χ.radius _).2) (fun e _=>(χ.smooth_q.of_le (by decide)).contDiffAt)
  have small:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have field:=zero_native_field F (spectralClass_compact (p+1) s.lower s.upper η 1) χ.open_O
    (fun e he=>χ.packed_in_O (spectral_packed_anchor F s ep he)) q c k4 g χ.width.w χ.width.smooth.continuous.measurable χ.cap χ.bounded χ.physical
  refine ⟨L+J,add_nonneg l0 j0,?_⟩
  filter_upwards [small.eventually tay,small.eventually bare,field] with n ta ba fe
  intro _ P st sp a ac h U mu
  let R:Entries (p+1):=correl P
  let e:=bareNuisance (R,a)
  let A:=canonicalFactor P
  let H:=Matrix.of (invEntries R)
  let z:=(n:ℝ)⁻¹
  obtain ⟨sa,inN,fac,dg,iv,hd,gr⟩:=canonical_nuisance P s.lower_pos s.upper_pos ep ac st sp
  have ra:(A*A.transpose,a)∈spectralClass (p+1) s.lower s.upper η 1:=by rw [fac];exact sa
  have zm:=fe P A H a ra dg iv fac mu
  have sc:h^2=z:=by dsimp [h,z];rw [inv_pow,sq_sqrt (Nat.cast_nonneg n)]
  rw [sc,fac] at zm;rw [zm]
  have eqz:bareColumn χ.C q (e,0)=a:=by
    have spA:spectrum (A*A.transpose) s.lower s.upper:=by rw [fac];exact OrdinaryCLT.scatter_cov_spectrum P sp
    have same':q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),a)]scatterRadius (p+1):=by rw [fac];exact ge e inN
    have qcap:q (A*A.transpose,a)<χ.C:=(χ.radius _).2
    have zz:=bare_column_level A H iv dg s.lower_pos s.upper_pos ep (ep.trans_le ac.1) ac.2 spA χ.C q same' qcap
    rw [fac] at zz;exact zz
  have ce:baseSlope χ.C q e=universalScalar (R,a):=
    (canonical_rank_comparison χ.C q (R,a) (fun i=>(st i).2) hd χ.smooth_q.continuous
       ((χ.smooth_q.of_le (by decide)).contDiffAt) (χ.radius _).1 (χ.radius _).2 (ge e inN)).1
  have co:c (R,a)=levelFamily0 (p+1) flag (R,a):=χ.scalar_eq sa
  have aa:=ta e inN;have bb:=ba e inN
  change |(referenceOrdinate 0 R H q a χ.C (fun S=>c (S,a)) (fun S=>k4 (S,a)) (fun S=>g (S,a)) (((z,0),0),0)-
    bareColumn χ.C q (e,z))-z*c (R,a)|≤L*z^2 at aa
  change |bareColumn χ.C q (e,z)-bareColumn χ.C q (e,0)-z*baseSlope χ.C q e|≤J*z^2 at bb
  rw [ce,eqz] at bb
  rw [co] at aa
  have add:= (abs_add_le _ _).trans (add_le_add aa bb)
  convert add using 1 <;> dsimp only [z,e,R,H,div_eq_mul_inv] <;> ring
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_fitted_zero_price
