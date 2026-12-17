import PackedReferenceContinuity
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference
open PolynomialBandShift (Frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 1600

/-- A single h-neighborhood works for the whole covariance/rank family and for
arbitrarily large retained true or Gaussian rows. For each such row the
neighborhood in its artificial Taylor amplitude may shrink. This ordering
is sufficient for every derivative at zero. No Gaussian mass is discarded. -/
theorem packed_event_germ {p k m:ℕ}[NeZero p](F:Frame p k 4)(K:Set (Entries p×ℝ))(hk:IsCompact K)
    (O:Set (EV k×ℝ×ℝ))(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2)∈O)
    (q c:Entries p×ℝ→ℝ)(g4:Entries p×ℝ→Tensor p 4)(g33:Entries p×ℝ→Slots p 3→Slots p 3→ℝ)
    (W:EV k×ℝ×ℝ→Vec p)(C M:ℝ)(rad:2*M≤C)(cap:∀v i,W v i≤M)
    (orig:EqOn W (fun x=>qcalibratedWidth q c g4 g33 (packedChart F x)) O):
    ∀ᶠ h:ℝ in 𝓝 0,∀(A:Mat p)(a:ℝ),((A*A.transpose:Entries p),a)∈K→(∀i,(A*A.transpose) i i=1)→
      ∀(x s:Fin m→Vec p)(b:Fin m→Bool),∀ᶠ u:Fin m→ℝ in 𝓝 0,
        let R:Entries p:=A*A.transpose
        let v:=fun l=>chosenRow R (x l) (s l) (b l)
        let m₀:=manyAxes (h^2) R v u
        {y:Vec p|∀i,|uMark (m₀,y) i|≤W (packedReferenceArg F R h a u x s b y) i}=
          fittedRegion (physicalFit q a (fun S=>c (S,a)) (fun S=>g4 (S,a)) (fun S=>g33 (S,a))) C m₀:=by
  let V:=closedBall (0:Vec p) C
  have cv:IsCompact V:=isCompact_closedBall ..
  let S:=K ×ˢ V
  have ks:IsCompact S:=hk.prod cv
  have all:∀ᶠ h:ℝ in 𝓝 0,∀e∈S,packedBaseArg F m e.1.1 h e.1.2 e.2∈O:=by
    apply ks.eventually_forall_of_forall_eventually
    intro e he
    have at0:packedBaseArg F m e.1.1 0 e.1.2 e.2∈O:=by rw [packed_base_zero];exact inc _ he.1
    exact (packed_base_continuous F m).continuousAt.eventually (op.mem_nhds at0)
  have base:∀ᶠ h:ℝ in 𝓝 0,1/2<sqrt (1-(m:ℝ)*h^2):=by
    have cont:Continuous (fun h:ℝ=>sqrt (1-(m:ℝ)*h^2)):=by fun_prop
    exact cont.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [all,base] with h ho hs
  intro A a ha dg x s b
  let R:Entries p:=A*A.transpose
  let v:=fun l=>chosenRow R (x l) (s l) (b l)
  have localO:∀ᶠ u:Fin m→ℝ in 𝓝 0,∀y∈V,packedReferenceArg F R h a u x s b y∈O:=by
    apply cv.eventually_forall_of_forall_eventually
    intro y hy
    have at0:packedReferenceArg F R h a 0 x s b y∈O:=by
      rw [packed_zero_rows]
      exact ho ((R,a),y) ⟨ha,hy⟩
    exact (packed_direction_continuous F R h a x s b).continuousAt.eventually (op.mem_nhds at0)
  have low:∀ᶠ u:Fin m→ℝ in 𝓝 0,∀i,1/2≤sqrt ((manyAxes (h^2) R v u).2.1 i i):=by
    apply Filter.eventually_all.2;intro i
    have cont:Continuous (fun u:Fin m→ℝ=>sqrt ((manyAxes (h^2) R v u).2.1 i i)):=by unfold manyAxes;fun_prop
    have at0:1/2<sqrt ((manyAxes (h^2) R v 0).2.1 i i):=by simpa [manyAxes,R,dg] using hs
    exact (cont.continuousAt.eventually (Ioi_mem_nhds at0)).mono (fun u hu=>le_of_lt hu)
  filter_upwards [localO,low] with u hu hl
  let m₀:=manyAxes (h^2) R v u
  apply bounded_extension_exact h a C M q c g4 g33 m₀ rfl _ rad hl
  · intro y i;exact cap _ _
  · intro y hy
    exact (orig (hu y hy)).trans (congrArg (qcalibratedWidth q c g4 g33) (packed_reference_chart F A h a u x s b y))

/-- Mean/precision can depend on all retained rows. At each finite large n the
entire packed Gaussian probability germ equals the physical reference germ. -/
theorem packed_probability_germ {p k m:ℕ}[NeZero p](F:Frame p k 4)(K:Set (Entries p×ℝ))(hk:IsCompact K)
    (O:Set (EV k×ℝ×ℝ))(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2)∈O)
    (q c:Entries p×ℝ→ℝ)(g4:Entries p×ℝ→Tensor p 4)(g33:Entries p×ℝ→Slots p 3→Slots p 3→ℝ)
    (W:EV k×ℝ×ℝ→Vec p)(C M:ℝ)(rad:2*M≤C)(cap:∀v i,W v i≤M)
    (orig:EqOn W (fun x=>qcalibratedWidth q c g4 g33 (packedChart F x)) O):
    ∀ᶠ h:ℝ in 𝓝 0,∀(A H:Mat p)(a:ℝ),((A*A.transpose:Entries p),a)∈K→(∀i,(A*A.transpose) i i=1)→
      ∀(x s:Fin m→Vec p)(b:Fin m→Bool),
      let R:Entries p:=A*A.transpose
      let v:=fun l=>chosenRow R (x l) (s l) (b l)
      (fun u=>
        let m₀:=manyAxes (h^2) R v u
        ∫y in {y:Vec p|∀i,|uMark (m₀,y) i|≤W (packedReferenceArg F R h a u x s b y) i},
          gaussianKernel (manyPrecision (m:=m) (h^2) H m₀) (manyMean m₀ v u) y) =ᶠ[𝓝 0]
      retainedOrdinate (h^2) R H q a C (fun S=>c (S,a)) (fun S=>g4 (S,a)) (fun S=>g33 (S,a)) v:=by
  filter_upwards [packed_event_germ (m:=m) F K hk O op inc q c g4 g33 W C M rad cap orig] with h valid
  intro A H a ha dg x s b R v
  filter_upwards [valid A a ha dg x s b] with u eq
  unfold retainedOrdinate;dsimp only
  rw [eq]

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.packed_probability_germ
