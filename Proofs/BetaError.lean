import BetaProductLimit
import BetaThreshold
namespace SelfNormalized.BetaError
open MeasureTheory Filter Real Set Specification PositiveScalar BetaPopulation DeletedGaussianTail BetaProductJet
open scoped Topology
noncomputable section
def err (s N p:ℕ)(x:ℝ):ℝ:=rectangleMass (row p) N (box p x)-expansion (row p) gaussianIdentity (box p x) s N
def term (s p:ℕ)(x:ℝ):ℝ:=signedCoefficient (row p) gaussianIdentity (box p x) (s+1) s/((ell p)^(3/2:ℝ))^s
theorem ep {p:ℕ}(pp:0<p):0<ell p:=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast pp)]
theorem wp {n p:ℕ}(np:0<n)(pp:0<p):0<wScale n p:=div_pos (rpow_pos_of_pos (ep pp) _) (sqrt_pos_of_pos (by exact_mod_cast np))
theorem diff (s:ℕ)(hs:2≤s):∃ C:ℝ,0<C ∧ ∀ N p,0<N→0<p→∀x,
 |err s N p x/(wScale N p)^s-term s p x|≤C*wScale N p:=by
 obtain ⟨C,cp,H⟩:=BetaRemainder.actual s hs
 refine ⟨C,cp,?_⟩
 intro N p np pp x
 have h:=H N p np pp _ (box_rect p x)
 have w:=wp np pp
 have e:0<(ell p)^(3/2:ℝ):=rpow_pos_of_pos (ep pp) _
 have n:0<sqrt N:=sqrt_pos_of_pos (by exact_mod_cast np)
 have id:term s p x*(wScale N p)^s=((sqrt N)⁻¹)^s*signedCoefficient (row p) gaussianIdentity (box p x) (s+1) s:=by
   unfold term wScale;rw [div_pow,inv_pow];field_simp
 rw [←id] at h
 rw [div_sub' (pow_ne_zero s w.ne'),abs_div,abs_of_pos (pow_pos w _),div_le_iff₀ (pow_pos w _)]
 simpa only [err,pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
theorem asymptotic (s:ℕ)(hs:2≤s):∃ L∈Ioo (0:ℝ) 1, ∃ D:ℝ,D≠0 ∧
 ∀(p:ℕ→ℕ)(x:ℕ→ℝ),Tendsto p atTop atTop→Tendsto (fun n=>(p n:ℝ)*Q (x n)) atTop (𝓝 L)→
 Tendsto (fun n=>term s (p n) (x n)) atTop (𝓝 D):=by
 obtain ⟨L,hL,d,hd,H⟩:=BetaProductLimit.actual s hs
 refine ⟨L,hL,d*((2:ℝ)^(3/2:ℝ))^s,mul_ne_zero hd (by positivity),?_⟩
 intro p x hp hq
 have hx:=BetaThreshold.threshold_diverges p x hp hq
 apply ((H p x hp hx hq).mul ((BetaThreshold.cubic hL.1 p x hp hq).pow s)).congr'
 filter_upwards [hx.eventually_gt_atTop 0] with n xp
 unfold term;rw [div_pow,pow_mul]
 field_simp
theorem small_of_cube (N p:ℕ→ℕ)(hp:Tendsto p atTop atTop)
 (h:Tendsto (fun m=>(ell (p m))^3/(N m:ℝ)) atTop (𝓝 0)):
 Tendsto (fun m=>wScale (N m) (p m)) atTop (𝓝 0):=by
 have H:=h.sqrt;rw [sqrt_zero] at H
 apply H.congr'
 filter_upwards [hp.eventually_gt_atTop 0] with m pm
 unfold wScale
 rw [sqrt_div (pow_nonneg (ep pm).le _),sqrt_eq_rpow,←rpow_natCast (ell _) 3,←rpow_mul (ep pm).le]
 norm_num
theorem subcritical {s:ℕ} {L D:ℝ}
 (T:∀(p:ℕ→ℕ)(x:ℕ→ℝ),Tendsto p atTop atTop→Tendsto (fun n=>(p n:ℝ)*Q (x n)) atTop (𝓝 L)→
 Tendsto (fun n=>term s (p n) (x n)) atTop (𝓝 D)) (hs:2≤s)
 (N p:ℕ→ℕ)(x:ℕ→ℝ)(hn:Tendsto N atTop atTop)(hp:Tendsto p atTop atTop)
 (hq:Tendsto (fun n=>(p n:ℝ)*Q (x n)) atTop (𝓝 L))
 (hw:Tendsto (fun n=>(ell (p n))^3/(N n:ℝ)) atTop (𝓝 0)):
 Tendsto (fun n=>err s (N n) (p n) (x n)/(wScale (N n) (p n))^s) atTop (𝓝 D):=by
 obtain ⟨C,_,H⟩:=diff s hs
 have b:=(small_of_cube N p hp hw).const_mul C
 rw [mul_zero] at b
 rw [←zero_add D]
 apply (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
   (by filter_upwards [hn.eventually_gt_atTop 0,hp.eventually_gt_atTop 0] with n np pp;exact H _ _ np pp (x n)) b)).add (T p x hp hq) |>.congr' _
 all_goals first | simp | exact Eventually.of_forall fun n=>sub_add_cancel _ _
end
end SelfNormalized.BetaError
#print axioms SelfNormalized.BetaError.subcritical
