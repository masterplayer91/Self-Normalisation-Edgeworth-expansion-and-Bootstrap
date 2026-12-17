import PriceTangent
import PriceJoint
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder

theorem flat_trans {f g b:ℝ→ℝ}{C d:ℝ}(b0:b 0=0)(db:HasDerivAt b 0 0)
    (bd:∀ᶠt in 𝓝 (0:ℝ),|f t-g t|≤C*|b t|)(dg:HasDerivAt g d 0):HasDerivAt f d 0:=by
  have e:f 0=g 0:=by
    have q:=mem_of_mem_nhds bd
    change |f 0-g 0|≤C*|b 0| at q
    simpa [b0,sub_eq_zero] using q
  have df:HasDerivAt (fun t=>f t-g t) 0 0:=by
    rw [hasDerivAt_iff_tendsto] at db ⊢
    simp only [b0,sub_self,sub_zero,smul_zero,Real.norm_eq_abs] at db
    simp only [e,sub_self,sub_zero,smul_zero,Real.norm_eq_abs]
    refine squeeze_zero' (g:=fun t:ℝ=>C*(|t|⁻¹*|b t|)) (Eventually.of_forall (fun t=>by positivity)) ?_ ?_
    · filter_upwards [bd] with t ht
      calc _ ≤ |t|⁻¹*(C*|b t|):=mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg _))
           _ = _ := by ring
    · simpa only [mul_zero] using db.const_mul C
  simpa using df.add dg

theorem abs_flat {f:ℝ→ℝ}(h0:f 0=0)(d:HasDerivAt f 0 0): HasDerivAt (fun t=>|f t|) 0 0:=by
  rw [hasDerivAt_iff_tendsto] at d ⊢
  simpa [h0,Real.norm_eq_abs] using d

/-- A freely chosen path of factors is allowed; the only derivatives in the
hypotheses concern its observable covariance, not any factorization. -/
theorem price_covariance_curve {p:ℕ}(D:ℝ→M (p+1))(H:M (p+1))(sym:H.transpose=H)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram (D 0)) κ K)
    (dh:∀i j,HasDerivAt (fun t=>gram (D t) i j) (H i j) 0)
    (I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(u v:Vec (p+1)):
    HasDerivAt (fun t=>factorBox (D t) I (u+t • v))
      ((∑i,v i*ddWord (factorBox (D 0) I) [i] u)+(∑i,∑j,H i j*ddWord (factorBox (D 0) I) [i,j] u)/2) 0:=by
  obtain ⟨σ,A,B,hs,hR,hH⟩:=realize_tangent (D 0) H sym kp sp
  obtain ⟨G,hG⟩:=full_factor_path A B σ
  have e0:gram (D 0)=gram (G 0):=by rw [hG];simpa using hR
  have ex(t:ℝ):gram (G t)=gram (D 0)+t • H+t^2 • gram B:=by rw [hG,gram_expand,hR,hH];abel
  have dG(i j:Fin (p+1)):HasDerivAt (fun t=>gram (G t) i j) (H i j) 0:=by
    simp_rw [ex];change HasDerivAt (fun t:ℝ=>_+t*_+t^2*_) _ _
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (H i j)).const_add (gram (D 0) i j)).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (gram B i j)))
  let b(t:ℝ):=maxEntry (gram (D t)-gram (G t))
  have b0:b 0=0:=by simp [b,maxEntry,e0]
  have db:HasDerivAt b 0 0:=by
    have each(i j:Fin (p+1)):HasDerivAt (fun t=>|gram (D t) i j-gram (G t) i j|) 0 0:=
      abs_flat (by rw [e0];simp) (by simpa using (dh i j).sub (dG i j))
    simpa only [b,maxEntry,Matrix.sub_apply,Finset.sum_const_zero] using HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ) (fun j _=>each i j))
  have gs:spectrum (gram (G 0)) κ K:=e0 ▸ sp
  obtain ⟨c,_,var⟩:=uniform_cov_box (p+1) kp Kp
  have eq:factorBox (D 0) I=factorBox (G 0) I:=by
    funext x;have z:=var _ _ sp gs 0 le_rfl (fun i j=>by rw [e0];simp) I hi x
    simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using z
  rw [eq,←hH]
  obtain ⟨C,_,M⟩:=uniform_cov_box (p+1) (half_pos kp) (add_pos Kp (half_pos kp))
  apply flat_trans (g:=fun t=>factorBox (G t) I (u+t • v)) (C:=C) b0 db _ (physical_price_shift I hi A B hs u v G hG)
  filter_upwards [local_spectrum (fun t=>gram (D t)) kp sp (fun i j=>(dh i j).continuousAt),
    local_spectrum (fun t=>gram (G t)) kp gs (fun i j=>(dG i j).continuousAt)] with t dt gt
  rw [abs_sub_comm,abs_of_nonneg (maxEntry0 _)]
  exact M _ _ gt dt (b t) (maxEntry0 _) (entry_le _) I hi _

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.price_covariance_curve
