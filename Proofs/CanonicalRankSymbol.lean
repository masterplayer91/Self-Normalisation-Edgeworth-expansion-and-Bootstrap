import RankBiasShape
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 950000
set_option maxRecDepth 2400

/-- On any two compact truncation balls, the limiting radius is strictly
inside both. Uniform continuity in the spatial argument makes the two
truncations identical on a neighborhood in the omission parameter. -/
theorem cap_radius_germ {p}{E:Type}[TopologicalSpace E](d:ℝ×Vec p→E)
    (dc:Continuous d)(b:E)(db:∀y,d (0,y)=b)(q q':E→ℝ)(qc:ContinuousAt q b)
    (same:q=ᶠ[𝓝 b]q'){C C':ℝ}(h:q b<C)(h':q b<C'):
    ∀ᶠ z:ℝ in 𝓝 0,
      {y:Vec p|‖y‖≤min C (q (d (z,y)))}={y:Vec p|‖y‖≤min C' (q' (d (z,y)))}:=by
  let D:=closedBall (0:Vec p) (max C C')
  have dom:∀ᶠ z:ℝ in 𝓝 0,∀y∈D,q (d (z,y))=q' (d (z,y)) ∧ q (d (z,y))<min C C':=by
    apply (isCompact_closedBall (0:Vec p) (max C C')).eventually_forall_of_forall_eventually
    intro y _
    have t:Tendsto d (𝓝 (0,y)) (𝓝 b):=by simpa only [db] using dc.continuousAt (x:=(0,y)) |>.tendsto
    exact t.eventually (same.and (qc.eventually (Iio_mem_nhds (lt_min h h'))))
  filter_upwards [dom] with z good
  ext y
  change ‖y‖≤min C (q (d (z,y))) ↔ ‖y‖≤min C' (q' (d (z,y)))
  by_cases hy:y∈D
  · obtain ⟨eq,lower⟩:=good y hy
    rw [←eq,min_eq_right ((lt_min_iff.mp lower).1.le),min_eq_right ((lt_min_iff.mp lower).2.le)]
  · have hy':¬‖y‖≤max C C':=fun h=>hy (mem_closedBall_zero_iff.mpr h)
    constructor
    · intro h;exact False.elim (hy' (le_trans (le_trans h (min_le_left ..)) (le_max_left ..)))
    · intro h;exact False.elim (hy' (le_trans (le_trans h (min_le_left ..)) (le_max_right ..)))

theorem bare_column_germ {p}(q q':FisherState p→ℝ)(e:Nuisance p)
    (qc:ContinuousAt q (e.1,e.2.2))(same:q=ᶠ[𝓝 (e.1,e.2.2)]q')
    {C C':ℝ}(h:q (e.1,e.2.2)<C)(h':q (e.1,e.2.2)<C'):
    (fun z:ℝ=>bareColumn C q (e,z))=ᶠ[𝓝 0](fun z=>bareColumn C' q' (e,z)):=by
  let d:=fun u:ℝ×Vec p=>(covMark (bareAxes e.1 u.1,u.2),e.2.2)
  have dc:Continuous d:=by
    refine Continuous.prodMk ?_ continuous_const
    apply continuous_pi;intro i;apply continuous_pi;intro l
    change Continuous (fun u:ℝ×Vec p=>e.1 i l-u.1*(sqrt (e.1 i i)*u.2 i)*(sqrt (e.1 l l)*u.2 l))
    fun_prop
  have db(y:Vec p):d (0,y)=(e.1,e.2.2):=by
    change (covMark (bareAxes e.1 0,y),e.2.2)=(e.1,e.2.2)
    refine Prod.ext ?_ rfl
    funext i l;simp [covMark,bareAxes]
  filter_upwards [cap_radius_germ d dc _ db q q' qc same h h'] with z hz
  let w:PathDomain p:=(((z,0),0),0)
  have mk:totalMark 0 e.1 w=bareAxes e.1 z:=by simp [w,totalMark,remainderScale,bareAxes]
  unfold bareColumn referenceOrdinate
  dsimp only
  rw [mk]
  suffices sets:fittedRegion (physicalFit q e.2.2 0 0 0) C (bareAxes e.1 z)=
      fittedRegion (physicalFit q' e.2.2 0 0 0) C' (bareAxes e.1 z) by rw [sets]
  simpa [fittedRegion,physicalFit,levelOffset,lin,CubeTensorMoments.bil,d] using hz

theorem bfield_germ {p}(q q':FisherState p→ℝ)(e:Nuisance p)(hq:q=ᶠ[𝓝 (e.1,e.2.2)]q'):
    bField q=ᶠ[𝓝 (bAnchor e)]bField q':=by
  let f:=fun v:BaselineState p=>(bScatter v,v.1.2.2)
  have cf:Continuous f:=(bscatter_smooth p 1).continuous.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have fb:f (bAnchor e)=(e.1,e.2.2):=by
    change (bScatter (bAnchor e),e.2.2)=(e.1,e.2.2)
    refine Prod.ext ?_ rfl
    funext i l;simp [bAnchor,bScatter]
  have tf:Tendsto f (𝓝 (bAnchor e)) (𝓝 (e.1,e.2.2)):=by simpa only [fb] using cf.continuousAt (x:=bAnchor e) |>.tendsto
  filter_upwards [tf.eventually hq] with t ht
  unfold bField;change normalized p (_,q (f t))=normalized p (_,q' (f t))
  rw [ht]

/-- A single definition valid for every admissible model, including every
stage of an empirical resample. Its numerical value on a regular chart
does not depend on cap, smooth extension, or covariance factor. -/
def universalScalar {p}(s:FisherState p):ℝ:=
  let q:=scatterRadius p
  deriv (fun z:ℝ=>bareColumn (1+q s) q (bareNuisance s,z)) 0
def universalFourth {p}(s:FisherState p):Tensor p 4:=rankFourth (scatterRadius p) s
def universalPair {p}(s:FisherState p)(i j:Slots p 3):ℝ:=rankPair (scatterRadius p) s i j
def universalBias {p}(s:FisherState p)(P:RowLaw p):ℝ:=
  universalScalar s+lin (universalFourth s) (moment P 4)+bil (universalPair s) (moment P 3) (moment P 3)

theorem canonical_rank_local {p}(C:ℝ)(q:FisherState (p+1)→ℝ)(s:FisherState (p+1))
    (qc:ContinuousAt q s)(diff:DifferentiableAt ℝ (bareColumn C q) (bareNuisance s,0))(cap:q s<C)(germ:q=ᶠ[𝓝 s]scatterRadius (p+1)):
    rankScalar C q s=universalScalar s ∧ rankFourth q s=universalFourth s ∧ rankPair q s=universalPair s:=by
  let e:=bareNuisance s
  let Q:=scatterRadius (p+1)
  have leaf:q s=Q s:=germ.eq_of_nhds
  have f:=bfield_germ q Q e germ
  have anchor:frozenNuisance q e=frozenNuisance Q e:=by simp only [frozenNuisance];rw [show q (e.1,e.2.2)=Q (e.1,e.2.2) from leaf]
  refine ⟨?_,?_,?_⟩
  · have ee:=bare_column_germ q Q e qc germ cap (C':=1+Q s) (by change q s<1+Q s;linarith only [leaf])
    have d:HasDerivAt (fun z:ℝ=>bareColumn C q (e,z)) (baseSlope C q e) 0:=
      diff.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    exact d.deriv.symm.trans ee.deriv_eq
  · change bFourth q e-bFourth Prod.snd (frozenNuisance q e)=bFourth Q e-bFourth Prod.snd (frozenNuisance Q e)
    rw [anchor]
    exact congrArg (fun k=>k-bFourth Prod.snd (frozenNuisance Q e)) (funext (pure_tensor_congr 4 (bLeft _) f))
  · funext i j
    change (bDouble q e i j-bDouble Prod.snd (frozenNuisance q e) i j)/2=(bDouble Q e i j-bDouble Prod.snd (frozenNuisance Q e) i j)/2
    rw [anchor]
    have hf:(fun z=>pureTensor 3 (bField q) (bRight _) z j)=ᶠ[𝓝 (bAnchor e)](fun z=>pureTensor 3 (bField Q) (bRight _) z j):=f.eventually_nhds.mono (fun _ h=>pure_tensor_congr 3 (bRight _) h j)
    rw [show bDouble q e i j=bDouble Q e i j from pure_tensor_congr 3 (bLeft _) hf i]
theorem canonical_rank_comparison {p}(C:ℝ)(q:FisherState (p+1)→ℝ)(s:FisherState (p+1))
    (dg:∀i,s.1 i i=1)(hd:0<Matrix.det (invEntries s.1))(qc:Continuous q)(qr:ContDiffAt ℝ 1 q s)
    (qp:0<q s)(cap:q s<C)(germ:q=ᶠ[𝓝 s]scatterRadius (p+1)):
    rankScalar C q s=universalScalar s ∧ rankFourth q s=universalFourth s ∧ rankPair q s=universalPair s:=
  canonical_rank_local C q s qc.continuousAt ((bare_column_smooth 1 le_rfl C q (bareNuisance s) dg hd qp cap qc qr).differentiableAt (by decide)) cap germ

/-- The canonical family has the same ambient Fisher-state germ as each
smooth continuation, not just the same values on correlation matrices. -/
theorem canonical_rank_smooth {p}(r:ℕ)(C:ℝ)(q:FisherState (p+1)→ℝ)(s:FisherState (p+1))
    (dR:(Matrix.of s.1).det≠0)(dg:∀i,s.1 i i=1)(hd:0<Matrix.det (invEntries s.1))
    (qc:Continuous q)(qr:ContDiffAt ℝ (r+6:ℕ) q s)(qp:0<q s)(cap:q s<C)(ge:q=ᶠ[𝓝 s]scatterRadius (p+1)):
    ContDiffAt ℝ r universalScalar s ∧ (∀i,ContDiffAt ℝ r (fun u=>universalFourth u i) s) ∧
    (∀i j,ContDiffAt ℝ r (fun u=>universalPair u i j) s):=by
  have qr1:ContDiffAt ℝ 1 q s:=qr.of_le (by exact_mod_cast (show 1≤r+6 by omega))
  have l:=bare_column_smooth 1 le_rfl C q (bareNuisance s) dg hd qp cap qc qr1
  let nu:=fun t:FisherState (p+1)=>(bareNuisance t,(0:ℝ))
  have nucont:ContinuousAt nu s:=by
    have b:ContDiffAt ℝ 1 (bareNuisance (p:=p+1)) s:=
      contDiffAt_fst.prodMk (((inv_smooth 1 dR).comp s contDiffAt_fst).prodMk contDiffAt_snd)
    exact b.continuousAt.prodMk continuousAt_const
  have vs:∀ᶠ t in 𝓝 s,ContDiffAt ℝ 1 (bareColumn C q) (nu t):=
    nucont.tendsto.eventually (l.eventually (by decide))
  have gv:∀ᶠ t in 𝓝 s,rankScalar C q t=universalScalar t ∧ rankFourth q t=universalFourth t ∧ rankPair q t=universalPair t:=by
    filter_upwards [vs,ge.eventually_nhds,qc.continuousAt.eventually (Iio_mem_nhds cap)] with t ht eq cp
    exact canonical_rank_local C q t qc.continuousAt (ht.differentiableAt (by decide)) cp eq
  obtain ⟨c,k,g⟩:=rank_shape_smooth r C q s dR dg hd qc qr qp cap
  refine ⟨c.congr_of_eventuallyEq (gv.mono (fun _ h=>h.1.symm)),?_,?_⟩
  · intro i;exact (k i).congr_of_eventuallyEq (gv.mono (fun _ h=>congrFun h.2.1.symm i))
  · intro i j;exact (g i j).congr_of_eventuallyEq (gv.mono (fun _ h=>congrFun (congrFun h.2.2.symm i) j))

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.canonical_rank_comparison

#print axioms SelfNormalized.CubeDensityChart.canonical_rank_smooth
