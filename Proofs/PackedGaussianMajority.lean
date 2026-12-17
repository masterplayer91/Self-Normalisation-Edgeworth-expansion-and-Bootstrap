import PackedNormalSubface
import PackedNormalSpectrum
open MeasureTheory Real Set Finset Function Filter
open scoped NNReal BigOperators ContDiff Classical Topology
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand
open EmpiricalGaussian CubeDensityChart BootstrapInterpolation EmpiricalReservoir
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ]
variable [MeasurableSpace Θ][BorelSpace Θ]

theorem projectedNormal_rescale {p k}(F:Frame p k 4)(A:Mat p)(z t h:ℝ)(v:EV k)(eq:z*t=h):
    projectedNormal F z (t • A) v=projectedNormal F h A v:=by
  unfold projectedNormal
  have q:(fun y:Vec p=>z • (t • A).mulVec y)=fun y=>h • A.mulVec y:=by
    funext x;rw [Matrix.smul_mulVec_assoc,smul_smul,eq]
  rw [q]

/-- Uniform and exact continuation for each signed subface, at the common
original physical row scale n^(-1/2), for every majority size m. -/
theorem packed_normal_piece_majority {p k}(F:Frame p k 4)(r:ℕ)(rp:1≤r){κ Λ R:ℝ}(kp:0<κ)(lp:0<Λ)
    (s:Fin p→Fin 3)(w:EV k×Θ→Vec p)(wd:ContDiff ℝ (r+1:ℕ) w)
    (cut:∀x,R<‖x‖→∀j,w x j=1):
    ∃K:ℝ,0≤K ∧ ∀ᶠ n:ℕ in atTop,∀m:ℕ,n≤4*m→m≤n→∀A:Mat p,spectrum (A*A.transpose) κ Λ→
    ∀v:EV k,lowGet F v=0→∀t:Θ,
    let h:=(sqrt (n:ℝ))⁻¹
    let U:=cubePiece (faceCoordinates F) (widthOnState F w h t) s
    ∀mu:MeasurableSet U, RegularApprox r 0 K ((step (projectedNormal F h A v))^[m] (indicatorTest U mu)):=by
  have k4:0<κ/4:=by positivity
  obtain ⟨ε,K,ep,k0,run⟩:=packed_gaussian_signed_subface F r rp (inv_pos.mpr k4).le (inv_pos.mpr lp) s w wd cut
  refine ⟨K,k0,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (ε⁻¹^2)] with n hn nh
  intro m nm mn A sp v zv t h U mu
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have mp:0<(m:ℝ):=by exact_mod_cast (by omega:0<m)
  have sn:=sqrt_pos.mpr np
  have sm:=sqrt_pos.mpr mp
  let z:=(sqrt (m:ℝ))⁻¹
  let c:=sqrt (m:ℝ)*h
  have e0:|h|≤ε:=by
    rw [abs_of_pos (inv_pos.mpr sn)]
    simpa only [inv_inv] using (inv_le_inv₀ sn (inv_pos.mpr ep)).mpr (le_sqrt_of_sq_le nh)
  have ec:(m:ℝ)*z^2=1:=by dsimp [z];rw [inv_pow,sq_sqrt mp.le];exact mul_inv_cancel₀ mp.ne'
  have et:z*c=h:=by dsimp [z,c];field_simp
  have ec2:c^2=(m:ℝ)/n:=by dsimp [c,h];rw [mul_pow,inv_pow,sq_sqrt mp.le,sq_sqrt np.le,div_eq_mul_inv]
  have lower:1/4≤c^2:=by
    rw [ec2,le_div_iff₀ np]
    have q:(n:ℝ)≤4*m:=by exact_mod_cast nm
    linarith only [q]
  have upper:c^2≤1:=by rw [ec2,div_le_one np];exact_mod_cast mn
  have vs:=scaled_spectrum A kp lp sp lower upper
  obtain ⟨H,iv,bH,lo⟩:=normal_precision_class _ k4 lp vs
  have a:=run h e0 (c • A) H iv bH lo m z ec v zv t mu
  have transport (P Q:Measure (EV k)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (eq:P=Q)
      (u:RegularApprox r 0 K ((step P)^[m] (indicatorTest U mu))):
      RegularApprox r 0 K ((step Q)^[m] (indicatorTest U mu)):=by subst Q;exact u
  exact transport _ _ (projectedNormal_rescale F A z c h v et) a

/-- The reference branch has no density on the packed mark space. The only
Gaussian integration is on the true numerator coordinates. The bound is for
the very same closed translated cube passed to the four-row interpolation. -/
theorem packed_gaussian_cube_majority {p k}(F:Frame p k 4)(r:ℕ)(rp:1≤r){κ Λ R:ℝ}(kp:0<κ)(lp:0<Λ)
    (w:EV k×Θ→Vec p)(wd:ContDiff ℝ (r+1:ℕ) w)(wp:∀x j,0≤w x j)
    (cut:∀x,R<‖x‖→∀j,w x j=1):
    ∃K:ℝ,0≤K ∧ ∀ᶠ n:ℕ in atTop,∀m:ℕ,n≤4*m→m≤n→∀A:Mat p,spectrum (A*A.transpose) κ Λ→
    ∀v:EV k,lowGet F v=0→∀t:Θ,
    let h:=(sqrt (n:ℝ))⁻¹
    let U:=positiveCube (faceCoordinates F) (widthOnState F w h t)
    ∀mu:MeasurableSet U, RegularApprox r 0 K ((step (projectedNormal F h A v))^[m] (indicatorTest U mu)):=by
  choose K kp₀ run using fun s:Fin p→Fin 3=>packed_normal_piece_majority F r rp kp lp s w wd cut
  refine ⟨∑s,K s,sum_nonneg (fun s _=>kp₀ s),?_⟩
  filter_upwards [Filter.eventually_all.mpr run] with n use
  intro m nm mn A sp v zv t h U mu
  have goal:=cube_regular_from_subfaces (projectedNormal F h A v) (faceCoordinates F) (widthOnState F w h t) (packed_faces_meas F)
    (width_meas F wd.continuous.measurable h t) (fun x j=>wp _ j) (fun _=>0) K
    (fun s=>use s m nm mn A sp v zv t _)
  simpa using goal
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.packed_gaussian_cube_majority
