import QuarticShapeCertificate
import CubePieceApproximation
open MeasureTheory Real Set Filter Finset Metric
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalReservoir EmpiricalCube BootstrapInterpolation EmpiricalEndpoint
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ][MeasurableSpace Θ][BorelSpace Θ]

def packedLaw {p k}(F:Frame p k 4)(P:RowLaw p)(h:ℝ):Measure (EV k):=(P:Measure (Vec p)).map (physicalLift F h)
theorem physicalLift_meas {p k}(F:Frame p k 4)(h:ℝ):Measurable (physicalLift F h):=
  (qrowLoad _ _).continuous.measurable.comp (measurable_const.smul ((EuclideanSpace.measurableEquiv (Fin k)).symm.measurable.comp
      (measurable_pi_lambda _ (fun i=>meas_feature F i))))
instance packed_law_prob {p k}(F:Frame p k 4)(P:RowLaw p)(h:ℝ):IsProbabilityMeasure (packedLaw F P h):=
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  isProbabilityMeasure_map (physicalLift_meas F h).aemeasurable

theorem packed_faces_meas {p k}(F:Frame p k 4):Measurable (faceCoordinates F):=
  measurable_pi_lambda _ (fun j=>(EuclideanSpace.proj (𝕜:=ℝ) (packedLin F j)).continuous.measurable)
def widthOnState {p k}(F:Frame p k 4)(w:EV k×Θ→Fin p→ℝ)(h:ℝ)(t:Θ)(x:EV k):Vec p:=
  w (qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h x,t)
theorem width_meas {p k}(F:Frame p k 4){w:EV k×Θ→Fin p→ℝ}(wm:Measurable w)(h:ℝ)(t:Θ):Measurable (widthOnState F w h t):=
  wm.comp ((qfitLoad _ _).continuous.measurable.prodMk measurable_const)

set_option maxHeartbeats 900000 in
theorem object_subface_regular {p k}[NeZero k](F:Frame p k 4)(r:ℕ)(rp:1≤r)
    {b ρ R:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(s:Fin p→Fin 3)(w:EV k×Θ→Fin p→ℝ)(wd:ContDiff ℝ (r+1:ℕ) w)
    (cut:∀v,R<‖v‖→∀j,w v j=1):
    ∃D H:ℝ,0≤D ∧ 0≤H ∧ ∀ᶠ n:ℕ in atTop, ∀m:ℕ,n≤4*m→m≤n→∀P:RowLaw p,
    standardRows P→localBand F P b ((n:ℝ)^9) ρ→∀t:Θ,
    let h:=(sqrt (n:ℝ))⁻¹
    let A:=cubePiece (faceCoordinates F) (widthOnState F w h t) s
    RegularApprox r (D/(n:ℝ)^6) H ((step (packedLaw F P h))^[m] (indicatorTest A (piece_measurable _ _ (packed_faces_meas F) (width_meas F wd.continuous.measurable h t) s))):=by
  let g:=shiftedWidth F s w
  have sd:=shift_smooth F s w wd
  have ct:=shift_support F s w cut
  obtain ⟨L,M,δ,lip,mp,dp,bd,sm,cert⟩:=global_compact_shape r g sd R ct
  obtain ⟨H,D,h0,d0,use⟩:=native_observation_block (E:=EV k) F r (Fintype.card (ActiveSide s)) (k+2) rp (by omega) bp r0 r1 g sd L lip mp dp bd ct sm cert
  refine ⟨D,H,d0,h0,?_⟩
  filter_upwards [use,(eventually_ge_atTop (1:ℕ)),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (δ⁻¹^2)] with n run nn lim
  intro m ml mn P std band t h A
  have nx:1≤(n:ℝ):=by exact_mod_cast nn
  have np:0<(n:ℝ):=zero_lt_one.trans_le nx
  have hh:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h1:h≤1:=(inv_le_one₀ (sqrt_pos.mpr np)).mpr (by simpa using sqrt_le_sqrt nx)
  have hd:h/2≤δ:=by
    apply (half_le_self hh.le).trans
    change (sqrt (n:ℝ))⁻¹≤δ
    simpa only [inv_inv] using (inv_le_inv₀ (sqrt_pos.mpr np) (inv_pos.mpr dp)).mpr (le_sqrt_of_sq_le lim)
  let d:=fun i=>PolynomialBandShift.deg (F.ex i)
  have reg:=run m ml mn P std band t (qsmallLoad d h) (row_load_norm d hh.le h1).2.2.2
    (orientProj F s) (orientVector F s) (fun j=>(orient_proj_norm F s j).1) (fun j=>(orient_proj_norm F s j).2.1)
    (fun j=>(orient_proj_norm F s j).2.2) (packedFrozen d hh.le h1 hd) (qrowLoad d h) A
    (piece_measurable _ _ (packed_faces_meas F) (width_meas F wd.continuous.measurable h t) s)
    (fun x z=>packed_region F s (fun y=>w (y,t)) hh.le h1 hd x z) hh
    (show (n:ℝ)*h^2=1 by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne'])
  exact reg

/-- For every globally continued quartic physical width, the actual observation
block admits a C^r translated test, simultaneously for all levels and all
native row laws, including discrete parents with only a finite Cramér window.
The cube is closed on every face. -/
theorem object_cube_regular {p k}[NeZero k](F:Frame p k 4)(r:ℕ)(rp:1≤r)
    {b ρ R:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(w:EV k×Θ→Fin p→ℝ)(wd:ContDiff ℝ (r+1:ℕ) w)
    (wp:∀v j,0≤w v j)(cut:∀v,R<‖v‖→∀j,w v j=1):
    ∃D H:ℝ,0≤D ∧ 0≤H ∧ ∀ᶠ n:ℕ in atTop, ∀m:ℕ,n≤4*m→m≤n→∀P:RowLaw p,
    standardRows P→localBand F P b ((n:ℝ)^9) ρ→∀t:Θ,
    let h:=(sqrt (n:ℝ))⁻¹
    let A:=positiveCube (faceCoordinates F) (widthOnState F w h t)
    RegularApprox r (D/(n:ℝ)^6) H ((step (packedLaw F P h))^[m] (indicatorTest A (positive_cube_measurable _ _ (packed_faces_meas F) (width_meas F wd.continuous.measurable h t)))):=by
  classical
  choose D H dp hp use using fun s:Fin p→Fin 3=>object_subface_regular F r rp bp r0 r1 s w wd cut
  refine ⟨∑s,D s,∑s,H s,sum_nonneg (fun i _=>dp i),sum_nonneg (fun i _=>hp i),?_⟩
  filter_upwards [Filter.eventually_all.mpr use] with n run
  intro m ml mn P std band t h A
  rw [Finset.sum_div]
  exact cube_regular_from_subfaces (packedLaw F P h) (faceCoordinates F) (widthOnState F w h t) (packed_faces_meas F)
    (width_meas F wd.continuous.measurable h t) (fun x j=>wp _ j) (fun s=>D s/(n:ℝ)^6) H (fun s=>run s m ml mn P std band t)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.object_cube_regular
