import AllOrderImage
open MeasureTheory Real Set Finset Filter
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E S:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem det_smooth (r:ℕ):ContDiff ℝ r (fun A:E→L[ℝ]E=>A.det):=by
  classical
  let b:=Module.finBasis ℝ E
  let Q:(E→L[ℝ]E)→ₗ[ℝ]Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ:=((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  let M: (E→L[ℝ]E)→L[ℝ]Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := LinearMap.toContinuousLinearMap Q
  have eqn:(fun A:E→L[ℝ]E=>A.det)=(fun A=>(M A).det):=by funext A;exact (LinearMap.det_toMatrix b A.toLinearMap).symm
  rw [eqn]
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum;intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod;intro i _
  let c:E→L[ℝ]ℝ:=LinearMap.toContinuousLinearMap (b.coord (σ i))
  have e:(fun A:E→L[ℝ]E=>(M A) (σ i) i)=c∘(ContinuousLinearMap.apply ℝ E (b i)):=by
    funext A;change (LinearMap.toMatrix b b A.toLinearMap) (σ i) i=_
    rw [LinearMap.toMatrix_apply];rfl
  rw [e];exact c.contDiff.comp (ContinuousLinearMap.apply ℝ E (b i)).contDiff

/-- Smoothness and bounds for all derivatives of the determinant on a
bounded family of operators. Norms of inverse operators are unnecessary. -/
theorem det_comp_jet {r:ℕ}(U D:ℝ)(Up:0≤U)(Dp:0≤D):
    ∃N:ℝ,0≤N ∧ ∀(A:S→(E→L[ℝ]E)),ContDiff ℝ r A →
      ∀s,‖A s‖≤U → (∀i:ℕ, 1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i A s‖≤D^i) →
      ∀j:ℕ,j≤r → ‖iteratedFDeriv ℝ j (fun x=>(A x).det) s‖≤N:=by
  let det:=fun A:E→L[ℝ]E=>A.det
  let K:=Metric.closedBall (0:E→L[ℝ]E) U
  have ds:ContDiff ℝ r det:=det_smooth _
  have each(i:Fin (r+1)):∃C:ℝ,∀z∈K,‖iteratedFDeriv ℝ (i:ℕ) det z‖≤C:=by
    have cp:Continuous (fun z:E→L[ℝ]E=>‖iteratedFDeriv ℝ (i:ℕ) det z‖):=
      (ds.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)).norm
    obtain ⟨C,bnd⟩:=(isCompact_closedBall (0:E→L[ℝ]E) U).bddAbove_image cp.continuousOn
    exact ⟨C,fun z hz=>bnd ⟨z,hz,rfl⟩⟩
  choose C hC using each
  let B:=∑i,|C i|
  have B0:0≤B:=sum_nonneg (fun i _=>abs_nonneg _)
  let cost:=fun j:ℕ=>(j.factorial:ℝ)*B*D^j
  have pos(j:ℕ):0≤cost j:=by dsimp [cost];positivity
  refine ⟨∑j∈range (r+1),cost j,sum_nonneg (fun j _=>pos j),?_⟩
  intro A ar s su jet j jr
  have bd(i:ℕ)(ij:i≤j):‖iteratedFDeriv ℝ i det (A s)‖≤B:=by
    let k:Fin (r+1):=⟨i,by omega⟩
    have a:=hC k (A s) (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using su)
    exact a.trans ((le_abs_self _).trans (single_le_sum (fun l _=>abs_nonneg (C l)) (mem_univ k)))
  exact (norm_iteratedFDeriv_comp_le ds ar (by exact_mod_cast jr) s bd
    (fun i hi ij=>jet i hi (ij.trans jr))).trans (single_le_sum (fun i _=>pos i) (mem_range.mpr (by omega : j<r+1)))
end SelfNormalized.ShapeInverse
