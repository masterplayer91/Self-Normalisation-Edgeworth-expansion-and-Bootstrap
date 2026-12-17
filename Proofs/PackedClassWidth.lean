import QuarticObservedSubfaces
import SpectralTaylor
open MeasureTheory Real Set Finset Filter Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir EmpiricalCube CubeTensorMoments EmpiricalPrice
open PolynomialBandShift (Frame)
def packedChart {p k}(F:Frame p k 4)(x:EV k×(ℝ×ℝ)):QChart p:=
  ((gatherData F x.1,x.2.1),x.2.2)
theorem packedChart_smooth {p k}(F:Frame p k 4)(r:ℕ):ContDiff ℝ r (packedChart F):=by
  have coord(i:Fin k):ContDiff ℝ r (fun x:EV k×(ℝ×ℝ)=>x.1 i):=
    (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp contDiff_fst
  have m:ContDiff ℝ r (fun v:EV k×(ℝ×ℝ)=> (gatherData F v.1).1):=contDiff_pi.mpr (fun j=>coord _)
  have S:ContDiff ℝ r (fun v:EV k×(ℝ×ℝ)=> (gatherData F v.1).2.1):=contDiff_pi.mpr (fun i=>contDiff_pi.mpr (fun j=>coord _))
  have T:ContDiff ℝ r (fun v:EV k×(ℝ×ℝ)=> (gatherData F v.1).2.2.1):=contDiff_pi.mpr (fun j=>coord _)
  have V:ContDiff ℝ r (fun v:EV k×(ℝ×ℝ)=> (gatherData F v.1).2.2.2):=contDiff_pi.mpr (fun j=>coord _)
  exact ((m.prodMk (S.prodMk (T.prodMk V))).prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)

def packedCoefficientClass {p k}(F:Frame p k 4)(K:Set (Entries p×ℝ))(B:ℝ):Set (EV k×(ℝ×ℝ)):=
  closedBall 0 B ∩ (packedChart F) ⁻¹' ((fun q:Entries p×ℝ=>anchorChart q.1 q.2) '' K)

theorem packed_coefficient_compact {p k}(F:Frame p k 4){K:Set (Entries p×ℝ)}(kc:IsCompact K)(B:ℝ):
  IsCompact (packedCoefficientClass F K B):=by
  have cc:Continuous (fun q:Entries p×ℝ=>anchorChart q.1 q.2):=by
    unfold anchorChart;fun_prop
  apply (isCompact_closedBall (0:EV k×(ℝ×ℝ)) B).inter_right
  exact ((kc.image cc).isClosed).preimage (packedChart_smooth F 1).continuous

/-- Selection of the global physical continuation is uniform in the Gaussian
level and correlation. It uses the actual coefficients on an open
neighborhood of the anchor class and stays positive for arbitrary translations. -/
theorem quartic_width_class {p k}(F:Frame p k 4)(r:ℕ)(K:Set (Entries p×ℝ))(kc:IsCompact K)(B:ℝ)
    (q c:Entries p×ℝ→ℝ)(g4:Entries p×ℝ→Tensor p 4)(g33:Entries p×ℝ→Slots p 3→Slots p 3→ℝ)
    (pos:∀u∈K,∀i,0<u.1 i i)(qp:∀u∈K,0<q u)(qs:∀u∈K,ContDiffAt ℝ (r+1:ℕ) q u)
    (cs:∀u∈K,ContDiffAt ℝ (r+1:ℕ) c u)(ks:∀u∈K,∀j,ContDiffAt ℝ (r+1:ℕ) (fun s=>g4 s j) u)
    (gs:∀u∈K,∀i j,ContDiffAt ℝ (r+1:ℕ) (fun s=>g33 s i j) u):
    ∃(w:EV k×(ℝ×ℝ)→Vec p)(O:Set (EV k×(ℝ×ℝ)))(c₀ C R:ℝ),
      IsOpen O ∧ packedCoefficientClass F K B⊆O ∧ EqOn w (fun x=>qcalibratedWidth q c g4 g33 (packedChart F x)) O ∧
      0<c₀ ∧ ContDiff ℝ (r+1:ℕ) w ∧ (∀x j,c₀≤w x j ∧ w x j≤C) ∧ (∀x,R<‖x‖→∀j,w x j=1):=by
  apply positive_fit_extension _ (packed_coefficient_compact F kc B)
  · intro x hx; obtain ⟨t,tK,atx⟩:=hx.2
    have sc:=quartic_width_smooth_at_anchor (r+1) q c g4 g33 t.1 t.2 (pos t tK) (qs t tK) (cs t tK) (ks t tK) (gs t tK)
    change anchorChart t.1 t.2=packedChart F x at atx
    rw [atx] at sc
    exact sc.comp x (packedChart_smooth F _).contDiffAt
  · intro x hx j;obtain ⟨t,tK,atx⟩:=hx.2
    rw [←atx]
    rcases t with ⟨S,a⟩
    have qpos:=qp (S,a) tK
    have qq:qscatter ((0,S,0,0):QuarticData p)=S:=by ext i j;simp [qscatter]
    have sz:qscatter ((0,S,(0:Tensor p 3 × Tensor p 4)):QuarticData p)=S:=by funext i j;simp [qscatter]
    apply mul_pos (sqrt_pos.mpr (pos (S,a) tK j))
    convert qpos using 2 <;> simp [anchorChart,qcalibratedWidth,qthird,qfourth,qscatter,CubeTensorMoments.lin,CubeTensorMoments.bil,sz]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.quartic_width_class
