import NativeResidualReference
import ProjectedDeletion
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference ProjectedSandwich BootstrapInterpolation
open PolynomialBandShift (Frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

theorem many_diagonal_pos {p m:ℕ}(R:Entries p)(dg:∀i,R i i=1)(h:ℝ)(om:0<1-(m:ℝ)*h^2)
    (u:Fin m→ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool)(i:Fin p):
    0<(manyAxes (h^2) R (fun l=>chosenRow R (x l) (s l) (b l)) u).2.1 i i:=by
  simp only [manyAxes,chosenRow,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,dg,mul_one]
  apply add_pos_of_pos_of_nonneg om;apply Finset.sum_nonneg;intro l _
  apply mul_nonneg (sq_nonneg _);cases b l <;> simp [lowerScatter,dg,mul_self_nonneg]

/-- At every sufficiently large, finite n, derivatives of any order at zero of
the true n−m fold projected-Gaussian smoothing of the closed fitted cube can
be calculated from its physical Gaussian integral. Uniformity in the sample
size threshold precedes quantification over arbitrary unbounded data and
Gaussian marks, their signs and the fitted covariance/rank. -/
theorem native_deleted_germ {p k m:ℕ}[NeZero p](F:Frame p k 4)(K:Set (Entries p×ℝ))(hk:IsCompact K)
    (O:Set (EV k×ℝ×ℝ))(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2)∈O)
    (q c:Entries p×ℝ→ℝ)(g4:Entries p×ℝ→Tensor p 4)(g33:Entries p×ℝ→Slots p 3→Slots p 3→ℝ)
    (W:EV k×ℝ×ℝ→Vec p)(wm:Measurable W)(C M:ℝ)(rad:2*M≤C)(cap:∀v i,W v i≤M)
    (orig:EqOn W (fun x=>qcalibratedWidth q c g4 g33 (packedChart F x)) O):
    ∀ᶠ n:ℕ in atTop,∀(A H:Mat p)(a:ℝ),((A*A.transpose:Entries p),a)∈K→(∀i,(A*A.transpose) i i=1)→H*(A*A.transpose)=1→
      ∀(x s:Fin m→Vec p)(b:Fin m→Bool),
      let h:=(sqrt (n:ℝ))⁻¹
      let R:Entries p:=A*A.transpose
      let G:=projectedNormal F h A (h^2 • packedScatter F R)
      let U:=positiveCube (faceCoordinates F) (widthOnState F W h (h,a))
      ∀mu:MeasurableSet U,
        (fun u:Fin m→ℝ=>((step G)^[n-m] (indicatorTest U mu)).value (∑l,packedBranch F R (u l) (x l) (s l) (b l))) =ᶠ[𝓝 0]
        retainedOrdinate (h^2) R H q a C (fun S=>c (S,a)) (fun S=>g4 (S,a)) (fun S=>g33 (S,a))
          (fun l=>chosenRow R (x l) (s l) (b l)):=by
  have small:Tendsto (fun n:ℕ=>(sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=by
    have t:Tendsto (fun n:ℕ=>(n:ℝ)^(1/2:ℝ)) atTop atTop:=(tendsto_rpow_atTop (by norm_num:0<(1/2:ℝ))).comp tendsto_natCast_atTop_atTop
    simpa only [Real.sqrt_eq_rpow] using t.inv_tendsto_atTop
  have ge:=small.eventually (packed_probability_germ (m:=m) F K hk O op inc q c g4 g33 W C M rad cap orig)
  filter_upwards [ge,eventually_ge_atTop (m+1)] with n good big
  intro A H a ha dg hin x s b h R G U mu
  have nl:0<n:=by omega
  have diff:0<n-m:=by omega
  have np:0<(n:ℝ):=by exact_mod_cast nl
  have hp:0<h:=inv_pos.2 (sqrt_pos.2 np)
  have norm:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have full:((n-m:ℕ):ℝ)+(m:ℝ)=n:=by exact_mod_cast (show n-m+m=n by omega)
  have tt:(((n-m:ℕ):ℝ)+(m:ℝ))*h^2=1:=by rw [full,norm]
  have dp:0<((n-m:ℕ):ℝ):=by exact_mod_cast diff
  have om:0<1-(m:ℝ)*h^2:=by
    have pos:=mul_pos dp (sq_pos_of_pos hp)
    linarith only [tt,pos]
  filter_upwards [good A H a ha dg x s b] with u hu
  rw [projected_deletion_measure F A m (n-m) h hp diff tt (packedScatter F R) U mu,
    native_residual_kernel F A H hin h a om W wm u x s b (many_diagonal_pos R dg h om u x s b)]
  exact hu
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_deleted_germ
