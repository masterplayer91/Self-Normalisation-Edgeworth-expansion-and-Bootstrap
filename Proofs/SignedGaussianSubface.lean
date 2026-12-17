import GaussianSubfaceLaw
open MeasureTheory ProbabilityTheory Real Finset Set Matrix
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion
open ProjectedSandwich (factorLaw)

theorem signed_sum_test {p k}(ι:Fin k↪Fin p)(e v:V k)(f:Fin p→ℝ):
   (∑j,signedFreq ι e v j*f j)=∑j,e j*v j*f (ι j):=by
  classical
  simp only [signedFreq,Finset.sum_mul];rw [Finset.sum_comm]
  apply sum_congr rfl;intro j _
  simp [ite_mul]

theorem signed_energy {p k}(ι:Fin k↪Fin p)(e v:V k)(sg:∀j,|e j|=1):
    rowEnergy (signedFreq ι e v)=rowEnergy v:=by
  let w:=signedFreq ι e v
  calc rowEnergy w=∑j,w j*w j:=by simp [rowEnergy,pow_two]
       _=∑j,e j*v j*w (ι j):=signed_sum_test ι e v w
       _=rowEnergy v:=by
         apply sum_congr rfl;intro j _
         change e j*v j*signedFreq ι e v (ι j)=(v j)^2
         rw [signed_freq_apply]
         have u: (e j)^2=1:=by rw [←sq_abs,sg];norm_num
         calc _=(e j)^2*(v j)^2:=by ring
              _=_:=by rw [u,one_mul]

theorem signed_bilinear {p k:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(B:Matrix (Fin k) (Fin k) ℝ)
    (ι:Fin k↪Fin p)(e v:V k)(gram:∀i j,(B*B.transpose) i j=e i*e j*((A*A.transpose) (ι i) (ι j))):
    GaussianOrthant.bil (B*B.transpose) v v=
      GaussianOrthant.bil (A*A.transpose) (signedFreq ι e v) (signedFreq ι e v):=by
  let R:=A*A.transpose
  let w:=signedFreq ι e v
  have one(i:Fin p):(∑j,R i j*w j)=∑j,e j*v j*R i (ι j):=by
    simpa only [mul_comm (R i _) (w _)] using signed_sum_test ι e v (R i)
  have two: (∑i,w i*(∑j,R i j*w j))=∑i,e i*v i*(∑j,R (ι i) j*w j):=
    signed_sum_test ι e v (fun i=>∑j,R i j*w j)
  change (∑i,∑j,v i*((B*B.transpose) i j*v j))=(∑i,∑j,w i*(R i j*w j))
  simp_rw [←Finset.mul_sum]
  rw [two];simp_rw [one]
  apply sum_congr rfl;intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl;intro j _;rw [gram];dsimp [R];ring

theorem certified_subface {p k:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(ι:Fin k↪Fin p)(e:V k)
    (sg:∀j,|e j|=1){κ K:ℝ}(diag:∀j,(A*A.transpose) j j=1)
    (spec:∀w:V p,κ*rowEnergy w≤GaussianOrthant.bil (A*A.transpose) w w ∧ GaussianOrthant.bil (A*A.transpose) w w≤K*rowEnergy w):
    ∃B:Matrix (Fin k) (Fin k) ℝ,
      (∀i j,(B*B.transpose) i j=e i*e j*((A*A.transpose) (ι i) (ι j))) ∧
      (∀j,(B*B.transpose) j j=1) ∧
      (∀z:V k,κ*rowEnergy z≤GaussianOrthant.bil (B*B.transpose) z z ∧ GaussianOrthant.bil (B*B.transpose) z z≤K*rowEnergy z) ∧
      (factorLaw A).map (fun x i=>e i*x (ι i))=factorLaw B:=by
  obtain ⟨B,gr,la⟩:=signed_gaussian_subface A ι e
  refine ⟨B,gr,?_,?_,la⟩
  · intro j;rw [gr,diag,mul_one,←sq,←sq_abs,sg];norm_num
  · intro z;have u:=spec (signedFreq ι e z);rwa [signed_energy ι e z sg,←signed_bilinear A B ι e z gr] at u
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.certified_subface
