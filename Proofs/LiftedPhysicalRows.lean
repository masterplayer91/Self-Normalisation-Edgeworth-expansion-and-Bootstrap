import PhysicalTensorResidual
import SignedRowJetPrice
open Real Set Finset Filter
open scoped Topology
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
abbrev AmpSpace₁ (E:Type*) := E×ℝ
abbrev AmpSpace₂ (E:Type*) := AmpSpace₁ E×ℝ
abbrev AmpSpace₃ (E:Type*) := AmpSpace₂ E×ℝ

def embedShape (v:RowShape E):RowShape (E×ℝ):=fun i=>(v i,0)
theorem embed_curve (v:RowShape E)(t:ℝ):rowCurve (embedShape v) t=(rowCurve v t,0):=by
  unfold rowCurve;simp [Fin.sum_univ_succ,embedShape]
theorem embed_norm (v:RowShape E)(sv:‖v‖≤1):‖embedShape v‖≤1:=by
  rw [pi_norm_le_iff_of_nonneg zero_le_one];intro i
  have p:‖v i‖≤1:=(norm_le_pi_norm v i).trans sv
  simpa [embedShape,Prod.norm_def] using p

def twoAmplitudeLift (a b:RowShape E)(u v:ℝ)(f:E→ℝ):AmpSpace₂ E→ℝ:=
    liftedAmplitude (embedShape a) u (liftedAmplitude b v f)
def threeAmplitudeLift (a b c:RowShape E)(u v w:ℝ)(f:E→ℝ):AmpSpace₃ E→ℝ:=
    liftedAmplitude (embedShape (embedShape a)) u (twoAmplitudeLift b c v w f)

def origin₂ (z:E):AmpSpace₂ E:=((z,0),0)
def ax₂₁ (u:ℝ):AmpSpace₂ E:=((0,0),u)
def ax₂₂ (v:ℝ):AmpSpace₂ E:=((0,v),0)
def origin₃ (z:E):AmpSpace₃ E:=(((z,0),0),0)
def ax₃₁ (u:ℝ):AmpSpace₃ E:=(((0,0),0),u)
def ax₃₂ (v:ℝ):AmpSpace₃ E:=(((0,0),v),0)
def ax₃₃ (w:ℝ):AmpSpace₃ E:=(((0,w),0),0)

theorem physical_pair_axes (a b:RowShape E)(u v:ℝ)(f:E→ℝ)(z:E)(s t:ℝ):
    twoAmplitudeLift a b u v f (axisPoint (origin₂ z) (ax₂₁ u) (ax₂₂ v) 0 s t 0)=ampOp a u s (ampOp b v t f) z:=by
  simp [twoAmplitudeLift,axisPoint,origin₂,ax₂₁,ax₂₂,ampOp,liftedAmplitude,embed_curve,smul_eq_mul,mul_comm,add_assoc]

theorem physical_triple_axes (a b c:RowShape E)(u v w:ℝ)(f:E→ℝ)(z:E)(s t r:ℝ):
    threeAmplitudeLift a b c u v w f (axisPoint (origin₃ z) (ax₃₁ u) (ax₃₂ v) (ax₃₃ w) s t r)=
       ampOp a u s (ampOp b v t (ampOp c w r f)) z:=by
  simp [threeAmplitudeLift,twoAmplitudeLift,axisPoint,origin₃,ax₃₁,ax₃₂,ax₃₃,ampOp,liftedAmplitude,embed_curve,smul_eq_mul,mul_comm,add_assoc]

theorem exact_pair_branch (a b:RowShape E)(u v:ℝ){f:E→ℝ}(sf:ContDiff ℝ 10 f)(z:E):
    tensorRem (planeJet (twoAmplitudeLift a b u v f) (origin₂ z) (ax₂₁ u) (ax₂₂ v))=curveRem a u (curveRem b v f) z:=by
  rw [show tensorRem (planeJet (twoAmplitudeLift a b u v f) (origin₂ z) (ax₂₁ u) (ax₂₂ v))=
      amplitudeResidual (fun s=>amplitudeResidual (fun t=>twoAmplitudeLift a b u v f (axisPoint (origin₂ z) (ax₂₁ u) (ax₂₂ v) 0 s t 0))) from
    physical_pair_identity (lifted_contDiff _ _ (lifted_contDiff _ _ sf)) ..]
  simp_rw [physical_pair_axes]
  exact two_amplitude_remainders a b u v (sf.of_le (by decide)) z

theorem exact_triple_branch (a b c:RowShape E)(u v w:ℝ){f:E→ℝ}(sf:ContDiff ℝ 10 f)(z:E):
    threeRem (physicalJet (threeAmplitudeLift a b c u v w f) (origin₃ z) (ax₃₁ u) (ax₃₂ v) (ax₃₃ w))=
        curveRem a u (curveRem b v (curveRem c w f)) z:=by
  have s3:ContDiff ℝ 10 (threeAmplitudeLift a b c u v w f):=lifted_contDiff _ _ (lifted_contDiff _ _ (lifted_contDiff _ _ sf))
  rw [physical_tensor_identity s3]
  simp_rw [physical_triple_axes]
  exact three_amplitude_remainders a b c u v w (sf.of_le (by decide)) z

theorem uniform_triple_lift [FiniteDimensional ℝ E](r:ℕ):
    ∃K:ℝ,1≤K ∧ ∀a b c:RowShape E,‖a‖≤1→‖b‖≤1→‖c‖≤1→∀u v w:ℝ,∀f:E→ℝ,∀H:ℝ,0≤H→ContDiff ℝ r f→
      (∀i≤r,∀z,‖iteratedFDeriv ℝ i f z‖≤H)→∀i≤r,∀x,‖iteratedFDeriv ℝ i (threeAmplitudeLift a b c u v w f) x‖≤ K*H:=by
  obtain ⟨C,c1,B⟩:=uniform_amplitude_lift (E:=E) r
  obtain ⟨D,d1,B'⟩:=uniform_amplitude_lift (E:=AmpSpace₁ E) r
  obtain ⟨K,k1,B''⟩:=uniform_amplitude_lift (E:=AmpSpace₂ E) r
  refine ⟨K*(D*C),one_le_mul_of_one_le_of_one_le k1 (one_le_mul_of_one_le_of_one_le d1 c1),?_⟩
  intro a b c ha hb hc u v w f H hp sf bf i ir x
  have h1:=B c hc w f H hp sf bf
  have h2:=B' (embedShape b) (embed_norm _ hb) v _ _ (mul_nonneg (zero_le_one.trans c1) hp) (lifted_contDiff c w sf) h1
  have h3:=B'' (embedShape (embedShape a)) (embed_norm _ (embed_norm _ ha)) u _ _ (by positivity) (lifted_contDiff _ _ (lifted_contDiff _ _ sf)) h2 i ir x
  exact h3.trans_eq (by ring)

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.exact_triple_branch
#print axioms SelfNormalized.EmpiricalCalibration.uniform_triple_lift
