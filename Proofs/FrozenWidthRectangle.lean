import FittedPhysicalAgreement
import PhysicalChartDomain
import GlobalScatterQuantile
import SpectralRankCharts
open Real Set MeasureTheory Finset Filter Metric
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments EmpiricalReservoir EmpiricalPrepivot EmpiricalOrdinary CubeTensorMoments BootstrapInterpolation
open PolynomialBandShift (Frame)
theorem observed_chart_domain_radius {p k}[NeZero p](F:Frame p k 4){D T:ℝ}(dp:0<D)(tp:0≤T){K:Set (Entries p×ℝ)}(kc:IsCompact K)
    {O:Set (EV k×(ℝ×ℝ))}(op:IsOpen O)(inside:packedCoefficientClass F K (1+sqrt k+T)⊆O):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    (∀ᵐy ∂(P:Measure (Vec p)),‖y‖≤D*sqrt n)→∀A:Mat p,A*A.transpose=correl P→∃Z:Set (Rows n p),
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤C*(1+M)/(n:ℝ)^2 ∧
    ∀x∉Z,∀a:ℝ,|a|≤T→(A*A.transpose,a)∈K→
    let h:=(sqrt (n:ℝ))⁻¹
    (fittedState F h x,h,a)∈O:=by
  have ⟨δ,ep,thick⟩:=(packed_coefficient_compact F kc _).exists_thickening_subset_open op inside
  obtain ⟨C,cp,use⟩:=packed_anchor_localization F ep dp
  refine ⟨C,cp,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (δ⁻¹^2)] with n nr
  intro _ P M mp std mom cap A fac
  obtain ⟨Z,cost,near⟩:=use n P mp std mom cap A fac
  refine ⟨Z,cost,?_⟩;intro x hx a a1 ac h
  have dg(i): (A*A.transpose) i i=1:=by rw [fac];exact (std i).2
  have b:‖(packedScatter F (A*A.transpose),(0:ℝ),a)‖≤1+sqrt k+T:=by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_le_iff]
    exact ⟨(packed_gram_bound F A dg).trans (by linarith),by positivity,a1.trans (by linarith only [sqrt_nonneg (k:ℝ)])⟩
  have anchor:(packedScatter F (A*A.transpose),(0:ℝ),a)∈packedCoefficientClass F K (1+sqrt k+T):=
    ⟨mem_closedBall_zero_iff.mpr b,⟨(A*A.transpose,a),ac,by unfold packedChart anchorChart;rw [packed_anchor_gather]⟩⟩
  apply thick (Metric.mem_thickening_iff.mpr ⟨_,anchor,?_⟩)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hs:h<δ:=by
    have a':δ⁻¹<sqrt (n:ℝ):=(Real.lt_sqrt (inv_nonneg.mpr ep.le)).mpr nr
    exact (inv_lt_comm₀ (sqrt_pos.mpr np) ep).2 (by simpa using a')
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos h0,max_lt_iff]
  exact ⟨by simpa only [dist_eq_norm] using near x hx,hs,ep⟩


def rawFrozenFamily {p:ℕ}(y:QChart p):Vec p:=qcalibratedWidth Prod.snd 0 0 0 y

theorem rawFrozen_width {p k n:ℕ}(F:Frame p k 4)(h t:ℝ)(x:Rows n p)(i:Fin p):
    rawFrozenFamily (packedChart F (loadedState F h t x)) i=sqrt (V₂ h x i i)*t:=by
  rw [loaded_chart];simp [rawFrozenFamily,qcalibratedWidth,obsData,CubeTensorMoments.lin,CubeTensorMoments.bil]

/-- The raw self-normalized empirical cube is represented by one smooth
positive continuation throughout a compact correlation/radius class.
Radii may be larger than one. Positivity of the continuation also isolates
all zero raw denominators inside the same priced localization event. -/
theorem raw_frozen_rectangle {p k:ℕ}[NeZero p](F:Frame p k 4)(r:ℕ){D:ℝ}(dp:0<D)
    (K:Set (Entries p×ℝ))(kc:IsCompact K)(diag:∀v∈K,∀i,0<v.1 i i)(rad:∀v∈K,0<v.2):
    ∃(w:EV k×(ℝ×ℝ)→Vec p)(O:Set (EV k×(ℝ×ℝ)))(T c J R C:ℝ),
      0≤T ∧ 0<c ∧ 0<C ∧ IsOpen O ∧ packedCoefficientClass F K (1+sqrt k+T)⊆O ∧
      EqOn w (fun y=>rawFrozenFamily (packedChart F y)) O ∧ ContDiff ℝ (r+1:ℕ) w ∧
      (∀x j,c≤w x j ∧ w x j≤J) ∧ (∀x,R<‖x‖→∀j,w x j=1) ∧ (∀v∈K,|v.2|≤T) ∧
      ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      (∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→∀A:Mat p,A*A.transpose=correl P→∀t:ℝ,(A*A.transpose,t)∈K→
      let h:=(sqrt (n:ℝ))⁻¹
      let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
      let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,t))
      |rectangleMass P n (GrowingGaussian.cube t)-μ.real {x:Rows n p|∑i,physicalLift F h (x i)∈U}|≤C*(1+M)/(n:ℝ)^2:=by
  obtain ⟨B,bb⟩:=kc.exists_bound_of_continuousOn (f:=fun v:Entries p×ℝ=>v.2) continuous_snd.continuousOn
  let T:=max 0 B
  have tp:0≤T:=le_max_left ..
  have radB(v)(hv:v∈K):|v.2|≤T:=(bb v hv).trans (le_max_right ..)
  obtain ⟨w,O,c,J,R,op,inc,eq,cp,wd,wp,cut⟩:=quartic_width_class F r K kc (1+sqrt k+T)
    Prod.snd 0 0 0 diag rad (fun _ _=>contDiff_snd.contDiffAt) (fun _ _=>contDiffAt_const)
    (fun _ _ _=>contDiffAt_const) (fun _ _ _ _=>contDiffAt_const)
  obtain ⟨C,Cp,ev⟩:=observed_chart_domain_radius F dp tp kc op inc
  refine ⟨w,O,T,c,J,R,C,tp,cp,Cp,op,inc,eq,wd,wp,cut,radB,?_⟩
  filter_upwards [ev] with n use
  intro _ P M mp st mom sup A fac t tK h μ U
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
  obtain ⟨Z,price,near⟩:=use P mp st mom sup A fac
  let V:={x:Rows n p|(fun j=>component x j)∈GrowingGaussian.cube t}
  let B':={x:Rows n p|∑i,physicalLift F h (x i)∈U}
  have same(x:Rows n p)(xz:x∉Z): x∈V ↔ x∈B':=by
    have iv:loadedState F h t x∈O:=near x xz t (radB _ tK) tK
    have bnd(i:Fin p):w (loadedState F h t x) i=sqrt (V₂ h x i i)*t:=
      (congrFun (eq iv) i).trans (rawFrozen_width F h t x i)
    have pos(i):0<V₂ h x i i:=by
      by_contra! ne;have q:=bnd i;rw [sqrt_eq_zero_of_nonpos ne,zero_mul] at q
      have z:0<w (loadedState F h t x) i:=cp.trans_le (wp _ i).1
      linarith only [z,q]
    have m:x∈V↔maximum .absolute x≤t:=(maximum_le_iff .absolute x t).symm
    rw [m,physical_cube_rule F h hp x pos t]
    change (∀j,|(∑i,physicalLift F h (x i)) (packedLin F j)|≤sqrt (V₂ h x j j)*t)↔
      ∀j,|(∑i,physicalLift F h (x i)) (packedLin F j)|≤w (loadedState F h t x) j
    simp_rw [bnd]
  have sub₁:V⊆B'∪Z:=by intro x vx;by_cases z:x∈Z;exact Or.inr z;exact Or.inl ((same x z).mp vx)
  have sub₂:B'⊆V∪Z:=by intro x bx;by_cases z:x∈Z;exact Or.inr z;exact Or.inl ((same x z).mpr bx)
  have l:μ.real V≤μ.real B'+μ.real Z:=(measureReal_mono sub₁).trans (measureReal_union_le ..)
  have rr:μ.real B'≤μ.real V+μ.real Z:=(measureReal_mono sub₂).trans (measureReal_union_le ..)
  change |μ.real V-μ.real B'|≤_
  exact (abs_le.mpr ⟨by linarith only [rr],by linarith only [l]⟩).trans price
open EmpiricalGaussian EmpiricalCube
open EmpiricalPrice (spectralClass spectralClass_compact factorOf gram_factorOf ps_of_spectrum)

/-- Compact radius image used by both finite-omission and fitted sample
localization. Its second coordinate is the true Gaussian critical value. -/
def frozenRadiusClass (p:ℕ)(κ K η:ℝ):Set (Entries p×ℝ):=
  (fun u:Entries p×ℝ=>(u.1,scatterRadius p u)) '' spectralClass p κ K η 1

theorem frozen_class_compact {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    IsCompact (frozenRadiusClass p κ K η) ∧
    (∀s∈frozenRadiusClass p κ K η,∀i,0<s.1 i i) ∧ (∀s∈frozenRadiusClass p κ K η,0<s.2):=by
  obtain ⟨q,O,c,C,R,cp,_,op,inc,eq,qd,bd,_,_⟩:=global_scatter_quantile (p:=p) (B:=1) 1 kp Kp ep
  have eqO:EqOn (scatterRadius p) q (spectralClass p κ K η 1):=fun _ hx=>(eq (inc hx)).symm
  have co:ContinuousOn (scatterRadius p) (spectralClass p κ K η 1):=qd.continuous.continuousOn.congr eqO
  refine ⟨(spectralClass_compact ..).image_of_continuousOn (continuous_fst.continuousOn.prodMk co),?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩ i;change 0<s.1 i i;rw [hs.2.2.2.1 i];norm_num
  · rintro _ ⟨s,hs,rfl⟩;change 0<scatterRadius p s;rw [eqO hs];exact cp.trans_le (bd s).1

theorem frozen_factor_mem {p:ℕ}[NeZero p]{κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(ac:a∈Icc η (1-η))
    (P:RowLaw p)(std:standardRows P)(spec:spectralBounds P κ K)(A:Mat p)(fa:A*A.transpose=correl P):
    ((A*A.transpose:Entries p),factorRadius A a)∈frozenRadiusClass p κ K η:=by
  have mem:((correl P:Entries p),a)∈spectralClass p κ K η 1:=by
    have h:=std_spectral_levels P kp (show 0<2*η by positivity) std spec
    simpa only [show 2*η/2=η by ring] using h a (by simpa only [show 2*η/2=η by ring] using ac)
  have dg(i):(A*A.transpose) i i=1:=by rw [fa];exact (std i).2
  have se:spectrum (A*A.transpose) κ K:=by rw [fa];exact mem.2.2.2.2
  have h:=gram_correlation_chart kp Kp ep ac A dg se
  refine ⟨(correl P,a),mem,Prod.ext fa.symm ?_⟩
  rw [←fa];exact h.2.2.2.2.1

/-- Open-set inclusion in the form used by the native deletion/germ theorems. -/
theorem frozen_anchor_in_domain {p k:ℕ}{κ K η T:ℝ}(F:Frame p k 4)(kp:0<κ)(tp:0≤T)
    {O:Set (EV k×ℝ×ℝ)}(inc:packedCoefficientClass F (frozenRadiusClass p κ K η) (1+sqrt k+T)⊆O)
    (tB:∀s∈frozenRadiusClass p κ K η,|s.2|≤T):
    ∀e∈frozenRadiusClass p κ K η,(packedScatter F e.1,(0:ℝ),e.2)∈O:=by
  intro e he
  obtain ⟨s,hs,ens⟩:=he
  subst e
  let R:=Matrix.of s.1
  have sy:R.transpose=R:=by ext i j;exact hs.2.2.1 j i
  let A:=factorOf R
  have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sy kp.le hs.2.2.2.2)
  let e:Entries p×ℝ:=(s.1,scatterRadius p s)
  have he:e∈frozenRadiusClass p κ K η:=⟨s,hs,rfl⟩
  have b:=packed_gram_bound F A (fun i=>by rw [fac];exact hs.2.2.2.1 i)
  rw [fac] at b
  have bd:‖(packedScatter F e.1,(0:ℝ),e.2)‖≤1+sqrt k+T:=by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_le_iff]
    exact ⟨b.trans (by linarith),by positivity,(tB e he).trans (by linarith only [sqrt_nonneg (k:ℝ)])⟩
  apply inc
  refine ⟨mem_closedBall_zero_iff.mpr bd,e,he,?_⟩
  have eq:=packed_anchor_gather F A
  rw [fac] at eq
  unfold packedChart anchorChart
  rw [show gatherData F (packedScatter F e.1)=_ from eq];rfl
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.raw_frozen_rectangle
