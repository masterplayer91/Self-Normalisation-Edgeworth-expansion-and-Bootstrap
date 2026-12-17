import LiftedPhysicalRows
import IntegratedTwoDefects
open Real Set MeasureTheory Finset
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open BootstrapInterpolation CubeTensorMoments
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

/-- Extract the actual fourth jet from a single matched row. -/
theorem one_price_branch (v:RowShape E)(w:ℝ){f:E→ℝ}(sf:ContDiff ℝ 10 f)(o:E):
    onePriceRem (liftedAmplitude v w f) (o,0) (0,w)=curveRem v w f o-
      rowCoefficient 4 0 (rowPlanePath (liftedAmplitude v w f) (o,0) (0,w) 0):=by
  let G:=liftedAmplitude v w f
  have sg:ContDiff ℝ 10 G:=lifted_contDiff v w sf
  let D:=fun i t=>planeJet G (o,0) (0,w) 0 i 0 t 0
  have ds(i:ℕ)(hi:i<2)(t):HasDerivAt (D i) (D (i+1) t) t:=(physical_derivatives sg (o,0) (0,w) 0 0 i 0 0 (by omega) t 0 0).1
  have p:amplitudeResidual (D 0)=D 0 1-(D 0 0+D 1 0+D 2 0/2):=by
    unfold amplitudeResidual;rw [curveDerivs 1 D (fun i hi=>ds i (by omega)),curveDerivs 2 D ds]
  have same:D 0=fun t=>ampOp v w t f o:=by funext t;simp [D,planeJet,physicalJet,axisWord,wordD,axisPoint,G,ampOp,mul_comm]
  change D 0 1-(D 0 0+D 1 0+D 2 0/2)-_=_
  rw [←p,same,ampOp_residual v w f (sf.of_le (by decide))]

theorem one_curve_price [FiniteDimensional ℝ E]:
    ∃K:ℝ,1≤K ∧ ∀{f:E→ℝ}{H:ℝ},0≤H→ContDiff ℝ 10 f→(∀i≤10,∀z,‖iteratedFDeriv ℝ i f z‖≤H)→
    ∀(v:RowShape E)(w:ℝ)(o:E),‖v‖≤1→0≤w→
    let J:=fun i=>rowCoefficient i 0 (rowPlanePath (liftedAmplitude v w f) (o,0) (0,w) 0)
    J 3=0→J 5=0→|curveRem v w f o-J 4|≤ K*H*w^6:=by
  obtain ⟨K,k1,bd⟩:=uniform_amplitude_lift (E:=E) 10
  refine ⟨K,k1,?_⟩;intro f H hp sf bf v w o hv wp J j3 j5
  have r:=one_row_price _ (lifted_contDiff v w sf) (o,0) (0,w) (mul_nonneg (zero_le_one.trans k1) hp)
    (fun _ _=>bd v hv w f H hp sf bf 6 (by decide) _) j3 j5
  rw [one_price_branch v w sf o] at r
  simpa [J,Prod.norm_def,abs_of_nonneg wp,wp] using r

theorem two_curve_price [FiniteDimensional ℝ E]:
    ∃K:ℝ,1≤K ∧ ∀{f:E→ℝ}{H:ℝ},0≤H→ContDiff ℝ 10 f→(∀i≤10,∀z,‖iteratedFDeriv ℝ i f z‖≤H)→
    ∀(a b:RowShape E)(u v:ℝ)(o:E),‖a‖≤1→‖b‖≤1→0≤u→0≤v→
    let J:=fun i j=>rowCoefficient i j (rowPlanePath (twoAmplitudeLift a b u v f) (origin₂ o) (ax₂₁ u) (ax₂₂ v))
    J 4 3=0→J 3 4=0→|curveRem a u (curveRem b v f) o-J 3 3|≤K*H*(u^5*v^3+u^4*v^4+u^3*v^5):=by
  obtain ⟨B,b1,bd⟩:=uniform_amplitude_lift (E:=E) 10
  obtain ⟨K,k1,bd'⟩:=uniform_amplitude_lift (E:=AmpSpace₁ E) 10
  refine ⟨K*B,one_le_mul_of_one_le_of_one_le k1 b1,?_⟩;intro f H hp sf bf a b u v o sa sb up vp J j43 j34
  have b':=bd b sb v f H hp sf bf
  have s:ContDiff ℝ 10 (twoAmplitudeLift a b u v f):=lifted_contDiff _ _ (lifted_contDiff _ _ sf)
  have p:=two_row_price _ s (origin₂ o) (ax₂₁ u) (ax₂₂ v) (show 0≤K*(B*H) by positivity)
    (fun _ _ _ _=>bd' (embedShape a) (embed_norm _ sa) u _ _ (by positivity) (lifted_contDiff _ _ sf) b' 8 (by decide) _) j43 j34
  unfold twoPriceRem at p;rw [exact_pair_branch a b u v sf o] at p
  have au:‖ax₂₁ (E:=E) u‖=u:=by simp [ax₂₁,Prod.norm_def,abs_of_nonneg up,up]
  have bv:‖ax₂₂ (E:=E) v‖=v:=by simp [ax₂₂,Prod.norm_def,abs_of_nonneg vp,vp]
  rw [au,bv] at p;exact p.trans_eq (by ring)
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.two_curve_price
