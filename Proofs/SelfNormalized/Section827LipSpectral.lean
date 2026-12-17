import SelfNormalized.Section826WeightCompact
import SelfNormalized.Section827Lip
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1800000
open scoped Topology ContDiff
variable {n m k p : ℕ}

variable {K:Set (ScatterSpace p)} {f:(ℝ×ℝ)→RankPlane p → ℂ} {S:Set (ℝ×ℝ)} {L a:ℝ}

/-- Smoothness of each scatter slice extends globally, since it vanishes off the compact set. -/
private theorem sliced_contDiff (kc:IsCompact K)
    (zero:∀u∈S, ∀z, z.2∉K → f u z = 0)
    (sm:∀s:NumSpace p, ∀t∈K, ∀u∈S,
      ContDiffAt ℝ (scatterOrder p+1:ℕ) (fun y:ScatterSpace p × (ℝ×ℝ) => f y.2 (s,y.1)) (t,u))
    {u:ℝ×ℝ} (hu:u∈S) (s:NumSpace p) :
    ContDiff ℝ (scatterOrder p:ℕ) (fun t => f u (s,t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht:t∈K
  · have less := (sm s t ht u hu).of_le
      (show (scatterOrder p:WithTop ℕ∞) ≤ ((scatterOrder p+1:ℕ):WithTop ℕ∞) from
        by exact_mod_cast Nat.le_succ (scatterOrder p))
    exact less.comp t (f:=fun x:ScatterSpace p => (x,u)) (contDiffAt_id.prodMk contDiffAt_const)
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [kc.isClosed.isOpen_compl.mem_nhds (show t∈Kᶜ from ht)] with x hx
  exact zero u hu (s,x) hx

/-- Restrict the joint smoothness estimates to produce a uniform band for
the divided difference. -/
private theorem sliced_diff_band (ln:0≤L) (kc:IsCompact K) (cv:Convex ℝ S)
    (supp:∀u∈S, Measurable (f u) ∧ ∀z,z.2∉K → f u z=0)
    (jets:∀s:NumSpace p, ∀t∈K, ∀u∈S,
      let h:=fun y:ScatterSpace p × (ℝ×ℝ) => f y.2 (s,y.1)
      ContDiffAt ℝ (scatterOrder p+1:ℕ) h (t,u) ∧
      ∀ j:ℕ, j ≤ scatterOrder p+1 → ‖iteratedFDeriv ℝ j h (t,u)‖ ≤ L*(1+‖s‖)^j)
    {u v:ℝ×ℝ} (hu:u∈S) (hv:v∈S) (ne:u≠v) (n:ℕ) :
    LocalBand 4 (scatterOrder p+1) n L K (fun z=>‖u-v‖⁻¹ • (f u z - f v z)) := by
  refine ⟨measurable_const.smul ((supp u hu).1.sub (supp v hv).1),?_⟩
  intro s _
  let d := ‖u-v‖
  have dp : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have sc {u:ℝ×ℝ} (hu:u∈S) := sliced_contDiff kc (u:=u) (f:=f) (S:=S) (fun w hw=>(supp w hw).2)
    (fun r t ht w hw=>(jets r t ht w hw).1) hu
  have smooth := (sc hu s).sub (sc hv s)
  refine ⟨smooth.const_smul (d⁻¹),?_,?_⟩
  · intro x hx
    simp only [(supp u hu).2 (s,x) hx, (supp v hv).2 (s,x) hx, sub_zero, smul_zero]
  intro t ht
  have ub (j:ℕ) (hj:j ≤ scatterOrder p) :
      ‖iteratedFDeriv ℝ j (fun x=>d⁻¹ • (f u (s,x) - f v (s,x))) t‖ ≤
        L * (1+‖s‖)^(scatterOrder p+1) := by
    let h:=fun y:ScatterSpace p × (ℝ×ℝ) => f y.2 (s,y.1)
    have lip:=jet_restrict_lip (h:=h) (t:=t) (m:=j) (L:=L*(1+‖s‖)^(j+1))
      cv hu hv (by positivity)
      (fun w hw=>(jets s t ht w hw).1.of_le (by exact_mod_cast Nat.succ_le_succ hj))
      (fun w hw=>(jets s t ht w hw).2 _ (Nat.succ_le_succ hj))
    rw [iteratedFDeriv_const_smul_apply' (smooth.contDiffAt.of_le (by exact_mod_cast hj)),
      norm_smul d⁻¹ (iteratedFDeriv ℝ j (fun x=>f u (s,x)-f v (s,x)) t),Real.norm_of_nonneg (by positivity : 0 ≤ d⁻¹)]
    refine (mul_le_mul_of_nonneg_left lip (by positivity:0≤d⁻¹)).trans ?_
    change d⁻¹ * (_ * d) ≤ _
    rw [mul_left_comm,inv_mul_cancel₀ dp.ne',mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Nat.succ_le_succ hj)) ln
  refine ⟨?_,ub _ le_rfl⟩
  simpa only [norm_iteratedFDeriv_zero] using ub 0 (Nat.zero_le _)

private theorem spectral_const_smul {g:RankPlane p→ℂ} {d V:ℝ} (dn:0≤d)
    (hg:spectralWeight volume a m n V g) :
    spectralWeight volume a m n (V*d) (fun z=>d • g z) := by
  have eq (z:RankPlane p): ‖d • g z‖*freqAmp z^12 = d*(‖g z‖*freqAmp z^12) := by
    rw [norm_smul, Real.norm_of_nonneg dn, mul_assoc]
  refine ⟨measurable_const.smul hg.1,?_,?_,?_⟩
  · simpa only [eq] using hg.2.1.const_mul d
  · simp_rw [eq]
    rw [integral_const_mul, mul_comm V d,mul_assoc]
    exact mul_le_mul_of_nonneg_left hg.2.2.1 dn
  · simp_rw [eq,mul_assoc d]
    rw [integral_const_mul,mul_comm V d]
    exact mul_le_mul_of_nonneg_left hg.2.2.2 dn

private theorem weight_norm_diff {u v:ℝ×ℝ} (ne:u≠v) (kc:IsCompact K)
    (zero:∀w∈S, ∀z, z.2∉K → f w z = 0)
    (sc:∀w∈S, ∀s:NumSpace p, Continuous (fun t => f w (s,t)))
    (hu:u∈S) (hv:v∈S) (n:ℕ) :
    (fun z=>scatterWeight 4 n (f u) z - scatterWeight 4 n (f v) z) =
      (fun z=>‖u-v‖ • scatterWeight 4 n (fun z=>‖u-v‖⁻¹ • (f u z - f v z)) z) := by
  funext z
  have dp : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let e := fun x:ScatterSpace p => Complex.exp ((-(∑i, x i*z.2 i):ℝ) * Complex.I)
  have ce:Continuous e:=by unfold e; fun_prop
  have it (w:ℝ×ℝ) (hw:w∈S) : Integrable (fun x=>e x * f w (z.1,x)) volume := by
    apply (ce.mul (sc w hw z.1)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact kc
    intro x hx
    by_contra no
    exact hx (by simp [zero w hw (z.1,x) no])
  by_cases h:‖z.1‖ ≤ (n:ℝ)^4
  · simp only [scatterWeight,if_pos h,scatterTransform]
    rw [← mul_sub, ← integral_sub (it u hu) (it v hv), ← mul_smul_comm, ← integral_smul]
    simp_rw [mul_smul_comm, smul_smul, mul_inv_cancel₀ dp.ne', one_smul, mul_sub]
    rfl
  simp only [scatterWeight,if_neg h,sub_zero,smul_zero]

/-- A spatial jet bound uniform on a convex parameter set gives Lipschitz
control of both spectral norms, at every pair of parameters, with the
constant chosen independently of the profiles and of the bandwidth. -/
theorem spectral_jet_lip (p:ℕ) {a L:ℝ} {K:Set (ScatterSpace p)}
    (ap:0<a) (ln:0≤L) (kc:IsCompact K) :
    ∃V:ℝ,0<V ∧ ∀(f:(ℝ×ℝ)→ RankPlane p → ℂ) (S:Set (ℝ×ℝ)),
    Convex ℝ S →
    (∀u∈S, Measurable (f u) ∧ ∀z,z.2∉K → f u z=0) →
    (∀s:NumSpace p, ∀t∈K, ∀u∈S, let h:=fun y:ScatterSpace p × (ℝ×ℝ) => f y.2 (s,y.1)
      ContDiffAt ℝ (scatterOrder p+1:ℕ) h (t,u) ∧
        ∀ j:ℕ, j ≤ scatterOrder p+1 → ‖iteratedFDeriv ℝ j h (t,u)‖ ≤ L*(1+‖s‖)^j) →
    ∀u∈S,∀v∈S,∀ n:ℕ,∀[NeZero n],
      spectralWeight volume a (4*firstOrder p (scatterOrder p+1)) n (V*‖u-v‖)
        (fun z=>scatterWeight 4 n (f u) z - scatterWeight 4 n (f v) z) := by
  obtain ⟨V,vp,wt⟩ := spectral_of_localBand p ap ln kc 4 (scatterOrder p+1)
  refine ⟨V,vp,?_⟩
  intro f S cv supp jets u hu v hv n _
  by_cases he:u=v
  · subst v
    simp [spectralWeight]
  have zero:=fun w hw=>(supp w hw).2
  have sc (w:ℝ×ℝ) (hw:w∈S) (s:NumSpace p):=
    (sliced_contDiff kc zero (fun r t ht w hw=>(jets r t ht w hw).1) hw s).continuous
  rw [weight_norm_diff he kc zero sc hu hv n]
  exact spectral_const_smul (norm_nonneg _) (wt n _ (sliced_diff_band ln kc cv supp jets hu hv he n))

#print axioms spectral_jet_lip

end SelfNormalized.TwoRunBounds
end
