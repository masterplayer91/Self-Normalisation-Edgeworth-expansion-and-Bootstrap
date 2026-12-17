import RawCubicSignedLaw
import RawAffineCovariance
import JointSignedGaussian
import NativeFiniteParents
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalGaussian EmpiricalReservoir GrowingGaussian
open EmpiricalEndpoint (NativeInputs)
open PolynomialBandShift (Frame)
open ProjectedSandwich (factorLaw)
theorem gaussian_closed_corner {p:ℕ}(A:M p)(t:Vec p):
    (factorLaw A).real (lowerEvent (fun _=>false) t)=factorBox A (fun j=>Iic (t j)) 0:=by
  rw [factorBox_asLaw A _ (fun _=>measurableSet_Iic)]
  simp only [lowerEvent,Bool.false_eq_true,if_false,Pi.zero_apply,add_zero,Set.mem_Iic]
theorem native_cubic_corner (p:ℕ)[NeZero p]{T B H b ρ:ℝ}
    (tp:0≤T)(Bp:0≤B)(Hp:0≤H)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃G C κ K:ℝ,0<G ∧ 0<C ∧ 0<κ ∧ 0<K ∧ ∀ᶠ n:ℕ in atTop,∀{q d:ℕ}
    (P:RowLaw p)(F:Frame p q d)(X:Vec p→Vec p)(A₀:M p){κ₀ K₀ β:ℝ},
    (3≤d)→NativeInputs (n:=n) P F X A₀ B b (G*maxFreq n p) ρ κ₀ K₀ β→
    ∀(L:Fin p→Vec (faceCount p)→L[ℝ]ℝ),(∀j,‖L j‖≤H)→
    let h:=(sqrt (n:ℝ))⁻¹
    let μ:Measure (Vec p):=P
    let Y:=cubicAffine X (meanFaceCell μ X h) (Function.Embedding.refl _) (fun _=>1) h L true
    ∃A:M p,gram A=physicalGram μ Y ∧ spectrum (gram A) κ K ∧ ∀t:Vec p,‖t‖≤T→
      |(transformedLaw (n:=n) μ Y).real (lowerEvent (fun _=>false) t)-
      signedCorner A t (h • thirdRow μ Y)|≤C*β:=by
  obtain ⟨G,C,κ,K,gp,cp,kp,Kp,ev⟩:=raw_cubic_signed_law p p le_rfl (M:=2+2*(p:ℝ)) tp Bp (by positivity) Hp bp r0 r1
  refine ⟨G,C,κ,K,gp,cp,kp,Kp,?_⟩
  filter_upwards [ev] with n useLaw
  intro q d P F X A₀ κ₀ K₀ β hd native L lb h μ Y
  haveI:IsProbabilityMeasure μ:=P.2
  obtain ⟨A,factorA,specA,g⟩:=useLaw μ X (fun x=>1+‖X x‖) F (β:=β) (Function.Embedding.refl _) (fun _=>1) L hd
    native.measurable (measurable_const.add native.measurable.norm) (by simp) lb native.envelope native.centered native.beta native.second native.fourth native.window
  refine ⟨A,factorA,specA,?_⟩
  intro t ht
  have H:=g (fun _=>false) t ht
  rw [gaussian_closed_corner] at H
  change |_-(_+h*(∑i,∑j,∑k,thirdRow μ Y i j k*_)/6)|≤_ at H
  simpa only [signedCorner,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using H

def rawFaceLoad {p}(t:Vec p)(j:Fin p):Vec (faceCount p)→L[ℝ]ℝ:=
  (t j/2) • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (faceCount p)=>ℝ) (faceSlot p (.inl (j,j))))

theorem raw_face_load_norm {p}(t:Vec p)(j:Fin p):‖rawFaceLoad t j‖≤‖t‖:=by
  apply (rawFaceLoad t j).opNorm_le_bound (norm_nonneg _);intro v
  change ‖(t j/2)*v (faceSlot p (.inl (j,j)))‖≤‖t‖*‖v‖
  rw [norm_mul];apply mul_le_mul _ (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_div];norm_num;exact (by linarith only [norm_le_pi_norm t j,Real.norm_eq_abs (t j),norm_nonneg t])

theorem physical_raw_score {p Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→Vec p)(h:ℝ)(t:Vec p)
    (diag:∀j,∫x,X x j*X x j ∂μ=1):
    cubicAffine X (meanFaceCell μ X h) (Function.Embedding.refl _) (fun _=>1) h (rawFaceLoad t) true=rawScore X t h:=by
  funext x j
  change 1*X x j-h*((t j/2)*(faceCell true h (X x) (faceSlot p (.inl (j,j)))-∫w,faceCell true h (X w) (faceSlot p (.inl (j,j))) ∂μ))=_
  simp only [faceCell,Equiv.symm_apply_apply,diag,rawScore,trialRow]
  ring

theorem physical_corrected_score {p Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→Vec p)(h:ℝ)(q:Whole p)(b:Bool):
    cubicAffine X (meanFaceCell μ X h) (Function.Embedding.refl _) (fun _=>1) h
      (fun j=>(fderiv ℝ (correctedFace b j) q).comp faceLoad) true=correctedScore μ X h q b:=by
  funext x j;change 1*X x j-_=X x j-_;rw [one_mul];rfl

theorem raw_native_score_law (p:ℕ)[NeZero p]{T B b ρ:ℝ}
    (tp:0≤T)(Bp:0≤B)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃G C κ K:ℝ,0<G ∧ 0<C ∧ 0<κ ∧ 0<K ∧ ∀ᶠ n:ℕ in atTop,∀{q d:ℕ}
    (P:RowLaw p)(F:Frame p q d)(X:Vec p→Vec p)(A₀:M p){κ₀ K₀ β:ℝ},
    (3≤d)→NativeInputs (n:=n) P F X A₀ B b (G*maxFreq n p) ρ κ₀ K₀ β→
    ∀t:Vec p,‖t‖≤T→
    let h:=(sqrt (n:ℝ))⁻¹
    let μ:Measure (Vec p):=P
    let Y:=rawScore X t h
    ∃A:M p,gram A=physicalGram μ Y ∧ spectrum (gram A) κ K ∧ ∀z:Vec p,‖z‖≤T→
       |(transformedLaw (n:=n) μ Y).real (lowerEvent (fun _=>false) z)-signedCorner A z (h • thirdRow μ Y)|≤C*β:=by
  obtain ⟨G,C,κ,K,gp,cp,kp,Kp,ev⟩:=native_cubic_corner p tp Bp tp bp r0 r1
  refine ⟨G,C,κ,K,gp,cp,kp,Kp,?_⟩
  filter_upwards [ev] with n useLaw
  intro q d P F X A₀ κ₀ K₀ β hd native t ht h μ Y
  have ans:=useLaw P F X A₀ hd native (rawFaceLoad t) (fun j=>(raw_face_load_norm t j).trans ht)
  dsimp only at ans
  rw [physical_raw_score μ X h t (fun j=>(native.gram j j).trans (native.diag j))] at ans
  exact ans

theorem corrected_native_score_law (p:ℕ)[NeZero p]{T B H b ρ:ℝ}
    (tp:0≤T)(Bp:0≤B)(Hp:0≤H)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃G C κ K:ℝ,0<G ∧ 0<C ∧ 0<κ ∧ 0<K ∧ ∀ᶠ n:ℕ in atTop,∀{q d:ℕ}
    (P:RowLaw p)(F:Frame p q d)(X:Vec p→Vec p)(A₀:M p){κ₀ K₀ β:ℝ},
    (3≤d)→NativeInputs (n:=n) P F X A₀ B b (G*maxFreq n p) ρ κ₀ K₀ β→
    ∀(v:Whole p)(b':Bool),(∀j,‖(fderiv ℝ (correctedFace b' j) v).comp faceLoad‖≤H)→
    let h:=(sqrt (n:ℝ))⁻¹
    let μ:Measure (Vec p):=P
    let Y:=correctedScore μ X h v b'
    ∃A:M p,gram A=physicalGram μ Y ∧ spectrum (gram A) κ K ∧ ∀z:Vec p,‖z‖≤T→
       |(transformedLaw (n:=n) μ Y).real (lowerEvent (fun _=>false) z)-signedCorner A z (h • thirdRow μ Y)|≤C*β:=by
  obtain ⟨G,C,κ,K,gp,cp,kp,Kp,ev⟩:=native_cubic_corner p tp Bp Hp bp r0 r1
  refine ⟨G,C,κ,K,gp,cp,kp,Kp,?_⟩
  filter_upwards [ev] with n useLaw
  intro q d P F X A₀ κ₀ K₀ β hd native v b' Lb h μ Y
  have ans:=useLaw P F X A₀ hd native _ Lb
  dsimp only at ans
  rw [physical_corrected_score μ X h v b'] at ans
  exact ans
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.raw_native_score_law
#print axioms SelfNormalized.EmpiricalPrice.corrected_native_score_law
