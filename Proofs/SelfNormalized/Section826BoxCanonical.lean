import SelfNormalized.Section826NoiseLaw
import SelfNormalized.Section826BoxFaces
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

theorem kernel_exists (p:ℕ):∃T:ℝ,0<T ∧ ∀n:ℕ,0<n →
    ∃(w:NumSpace p→ℂ) (K:NumSpace p→ℝ),KernelLaw n T w K:=by
  obtain ⟨T,tp,e⟩:=exists_band_noise (degreeSlots p 1)
  refine ⟨T,tp,?_⟩
  intro n hn
  obtain ⟨w,K,wc,wi,bd,cut,kc,ki,nn,mass,tail,inv⟩:=e n hn
  exact ⟨w,K,⟨wc,wi,bd,cut,kc,ki,nn,mass,tail,inv⟩⟩

def exactWidth (x:Rows n p) (b:ℝ) (t:ScatterSpace p) (i:degreeSlots p 1):ℝ:=
  movingWidth (planeScatter x (0,t)) b ((linearEquiv p).symm i)

theorem exact_at (x:Rows n p) (b:ℝ) (z:RankPlane p) (j:Fin p):
    exactWidth x b z.2 (linearSlot j)=movingWidth (planeScatter x z) b j:=by
  change movingWidth (planeScatter x (0,z.2)) b ((linearEquiv p).symm (linearEquiv p j))=_
  rw [Equiv.symm_apply_apply]
  rfl

def inset (n:ℕ) (ψ:ScatterSpace p→NumSpace p) (t:ScatterSpace p) (i:degreeSlots p 1):=
  ψ t i-1/(n:ℝ)^2

def outset (n:ℕ) (ψ:ScatterSpace p→NumSpace p) (t:ScatterSpace p) (i:degreeSlots p 1):=
  ψ t i+1/(n:ℝ)^2

theorem exact_gap (x:Rows n p) (b:ℝ) (z:RankPlane p)
    (ψ:ScatterSpace p→NumSpace p) (e:ψ z.2=exactWidth x b z.2):
    FaceGap x b (inset n ψ) (outset n ψ) z:=by
  intro j
  simp only [inset,outset,e,exact_at,sub_add_cancel,le_refl,and_self]

/-- The actual moving rectangle is squeezed, point by point, by two
numerator Fourier integrals with cutoff n^4. This spatial estimate
does not require a smooth scatter chart or any assumption on the law. -/
theorem universal_squeeze (p:ℕ):∃T:ℝ,0<T ∧ ∀n:ℕ,0<n →
    ∃w:NumSpace p→ℂ,Continuous w ∧ (∀s,‖w s‖≤1) ∧
      ∀(x:Rows n p)(b:ℝ)(z:RankPlane p),
      let L:=boxProfile w (fun _=>1) (inset n (exactWidth x b))
      let U:=boxProfile w (fun _=>1) (outset n (exactWidth x b))
      let q:=(movingCube x b).indicator (fun _=>(1:ℝ)) z
      (bandTrial 4 n L z).re∈Icc (0:ℝ) 1 ∧ (bandTrial 4 n U z).re∈Icc (0:ℝ) 1 ∧
      (bandTrial 4 n L z).re≤q+T/(n:ℝ)^2 ∧ q≤(bandTrial 4 n U z).re+T/(n:ℝ)^2:=by
  obtain ⟨T,tp,k⟩:=kernel_exists p
  refine ⟨T,tp,?_⟩
  intro n hn
  obtain ⟨w,K,q⟩:=k n hn
  refine ⟨w,q.wc,q.bd,?_⟩
  intro x b z L U h
  have one:∀_:ScatterSpace p,(1:ℝ)∈Icc (0:ℝ) 1:=fun _=>⟨zero_le_one,le_rfl⟩
  exact ⟨trial_unit q (χ:=fun _=>1) one _ _,trial_unit q (χ:=fun _=>1) one _ _,
    box_squeeze (χ:=fun _=>1) q tp.le (exact_gap x b z _ rfl) rfl⟩

#print axioms universal_squeeze

end SelfNormalized.TwoRunBounds
end
