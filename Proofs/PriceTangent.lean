import PriceGeometry
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder

theorem quadratic_derivative {f g:ℝ→ℝ}{C d:ℝ}(bd:∀ᶠ t in 𝓝 (0:ℝ),|f t-g t|≤C*t^2)(hg:HasDerivAt g d 0):
    HasDerivAt f d 0:=by
  have e:f 0=g 0:=by
    have z:=mem_of_mem_nhds bd
    change |f 0-g 0|≤C*(0:ℝ)^2 at z
    simpa [sub_eq_zero] using z
  have h:HasDerivAt (fun t=>f t-g t) 0 0:=by
    rw [hasDerivAt_iff_tendsto]
    simp only [e,sub_self,sub_zero,smul_zero]
    apply squeeze_zero' (g:=fun t:ℝ=>C*|t|) (Eventually.of_forall (fun t=>by positivity))
    · filter_upwards [bd] with t ht
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      calc |t|⁻¹*|f t-g t| ≤ |t|⁻¹*(C*t^2):=mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg _))
        _ = C*|t| :=by
          by_cases tz : t = 0
          · simp [tz]
          · rw [←sq_abs t];field_simp [abs_ne_zero.mpr tz];rw [mul_assoc,←pow_two,sq_abs]
    · simpa using ((tendsto_const_nhds (x:=C) (f:=𝓝 (0:ℝ))).mul (continuous_abs.tendsto (0:ℝ)))
  have q:=h.add hg
  simpa using q

theorem transfer_factor_path {p:ℕ}(A D:ℝ→M p){κ K:ℝ}(kp:0<κ)(Kp:0<K)
    (sp:spectrum (gram (A 0)) κ K)(base:gram (D 0)=gram (A 0))
    (ca:∀i j,ContinuousAt (fun t=>gram (A t) i j) 0)
    (cd:∀i j,ContinuousAt (fun t=>gram (D t) i j) 0)
    {L:ℝ}(L0:0≤L)(near:∀ᶠt in 𝓝 (0:ℝ),∀i j,|gram (D t) i j-gram (A t) i j|≤L*t^2)
    (I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(u:ℝ→Vec p){d:ℝ}
    (hg:HasDerivAt (fun t=>factorBox (A t) I (u t)) d 0):
    HasDerivAt (fun t=>factorBox (D t) I (u t)) d 0:=by
  obtain ⟨C,_,M⟩:=uniform_cov_box p (half_pos kp) (add_pos Kp (half_pos kp))
  have sD:spectrum (gram (D 0)) κ K:=base ▸ sp
  apply quadratic_derivative (g:=fun t=>factorBox (A t) I (u t)) (C:=C*L) _ hg
  filter_upwards [local_spectrum (fun t=>gram (A t)) kp sp ca,local_spectrum (fun t=>gram (D t)) kp sD cd,near] with t at_ dt nt
  rw [abs_sub_comm,mul_assoc]
  exact M _ _ at_ dt _ (mul_nonneg L0 (sq_nonneg _)) nt I hi (u t)

def maxEntry {p:ℕ}(H:M p):ℝ:=∑i,∑j,|H i j|
theorem maxEntry0 {p:ℕ}(H:M p):0≤maxEntry H:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>abs_nonneg _))
theorem entry_le {p:ℕ}(H:M p)(i j:Fin p):|H i j|≤maxEntry H:=
  (Finset.single_le_sum (fun k (_:k∈Finset.univ)=>abs_nonneg (H i k)) (Finset.mem_univ j)).trans
   (Finset.single_le_sum (fun k (_:k∈Finset.univ)=>Finset.sum_nonneg (fun l _=>abs_nonneg (H k l))) (Finset.mem_univ i))

/-- Construction of a comparison factor whose Gram curve agrees through first
order with a prescribed affine covariance, with an explicit quadratic difference.
The original path only needs a local covariance representation. -/
theorem affine_comparison {p:ℕ}(D:ℝ→M p)(H:M p)(sym:H.transpose=H){κ K:ℝ}(kp:0<κ)
    (sp:spectrum (gram (D 0)) κ K)
    (aff:∀ᶠt in 𝓝 (0:ℝ),gram (D t)=gram (D 0)+t • H):
  ∃(σ:ℝ)(A B:M p)(G:ℝ→M p),0<σ ∧ tangent A B=H ∧
    (∀t,gram (G t)=gram (A+t • B)+Matrix.diagonal (fun _=>σ^2)) ∧ gram (D 0)=gram (G 0) ∧
    (∀i j,ContinuousAt (fun t=>gram (G t) i j) 0) ∧
    (∀i j,ContinuousAt (fun t=>gram (D t) i j) 0) ∧
    (∀ᶠt in 𝓝 (0:ℝ),∀i j,|gram (D t) i j-gram (G t) i j|≤maxEntry (gram B)*t^2):=by
  obtain ⟨σ,A,B,hs,hR,hH⟩:=realize_tangent (D 0) H sym kp sp
  obtain ⟨G,hG⟩:=full_factor_path A B σ
  have e0:gram (D 0)=gram (G 0):=by rw [hG];simpa using hR
  have ex(t:ℝ):gram (G t)=gram (D 0)+t • H+t^2 • gram B:=by rw [hG,gram_expand,hR,hH];abel
  refine ⟨σ,A,B,G,hs,hH,hG,e0,?_,?_,?_⟩
  · intro i j;simp_rw [ex]; change ContinuousAt (fun t:ℝ=>_+t*_+t^2*_) 0;fun_prop
  · intro i j
    have q: (fun t=>gram (D t) i j) =ᶠ[𝓝 0] (fun t:ℝ=>gram (D 0) i j+t*H i j):=by filter_upwards [aff] with t ht;rw [ht];rfl
    exact ((show ContinuousAt (fun t:ℝ=>gram (D 0) i j+t*H i j) 0 by fun_prop).congr q.symm)
  · filter_upwards [aff] with t ht
    intro i j;rw [ht,ex]
    change |(_+t*_)-(_+t*_+t^2*gram B i j)|≤_
    simp only [sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg t)]
    rw [mul_comm (maxEntry _)]
    exact mul_le_mul_of_nonneg_left (entry_le _ i j) (sq_nonneg _)

/-- Price's covariance derivative for the law of an actual arbitrary
nondegenerate Gaussian vector, along every symmetric covariance direction.
No differentiability of the chosen Gram factors is assumed. -/
theorem price_affine_covariance {p:ℕ}(D:ℝ→M (p+1))(H:M (p+1))(sym:H.transpose=H)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram (D 0)) κ K)
    (aff:∀ᶠt in 𝓝 (0:ℝ),gram (D t)=gram (D 0)+t • H)
    (I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(u:Vec (p+1)):
    HasDerivAt (fun t=>factorBox (D t) I u)
      ((∑i,∑j,H i j*ddWord (factorBox (D 0) I) [i,j] u)/2) 0:=by
  obtain ⟨σ,A,B,G,s0,hT,hG,q0,mc,md,near⟩:=affine_comparison D H sym kp sp aff
  have gs:spectrum (gram (G 0)) κ K:=q0 ▸ sp
  obtain ⟨C,_,var⟩:=uniform_cov_box (p+1) kp Kp
  have eq:factorBox (D 0) I=factorBox (G 0) I:=by
    funext x;have z:=var _ _ sp gs 0 le_rfl (fun i j=>by rw [q0];simp) I hi x
    simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using z
  rw [eq,←hT]
  exact transfer_factor_path G D kp Kp gs q0 mc md (maxEntry0 _) near I hi (fun _=>u) (physical_price I hi A B s0 u G hG)
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.price_affine_covariance
