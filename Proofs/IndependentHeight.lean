import IndependentFromScalar
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators Topology
def height (n p:ℕ):ℝ:=sqrt (8*(ell p+log n))

theorem floorAtHeight {n p:ℕ}(hn:0<n)(hp:0<p){w:ℝ}(w0:0≤w):
    (p:ℝ)*remoteFloor w (height n p)≤(2+w*exp 9)/(n:ℝ)^2:=by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have pp:0<(p:ℝ):=by exact_mod_cast hp
  have en:0≤log (n:ℝ):=log_nonneg (by exact_mod_cast hn)
  have ep:0≤log (p:ℝ):=log_nonneg (by exact_mod_cast hp)
  have h:(height n p)^2=8*(ell p+log n):=sq_sqrt (by dsimp [ell];linarith)
  have F:exp (-(height n p)^2/4)≤(p:ℝ)⁻¹*((n:ℝ)^2)⁻¹:=by
    rw [←Real.exp_log pp,←Real.exp_log np,←Real.exp_neg,←Real.exp_nat_mul,←Real.exp_neg,←Real.exp_add,exp_le_exp]
    simp only [Real.log_exp,Nat.cast_ofNat] at *
    rw [h];unfold ell;linarith
  unfold remoteFloor
  calc _≤(p:ℝ)*((2+w*exp 9)*((p:ℝ)⁻¹*((n:ℝ)^2)⁻¹)):=by gcongr
       _=_:=by field_simp;ring

theorem heightPowers {n p:ℕ}(hn:0<n)(hp:0<p){r:ℝ}(r0:0≤r)(r6:r≤6):
    (1+|height n p|)^r≤(5:ℝ)^(6:ℕ)*((ell p)^(r/2)+(1+log n)^(r/2)):=by
  let E:=max (ell p) (1+log n)
  have lp:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have ln:0≤log (n:ℝ):=log_nonneg (by exact_mod_cast hn)
  have pe:ell p≤E:=le_max_left ..
  have ne:1+log (n:ℝ)≤E:=le_max_right ..
  have e1:1≤E:=lp.trans pe
  have ep:0≤E:=by linarith
  have er:1≤sqrt E:=by rw [Real.le_sqrt (by norm_num) ep];simpa using e1
  have eh:height n p≤4*sqrt E:=by
    apply (sqrt_le_iff ..).mpr
    constructor
    · positivity
    · nlinarith [sq_sqrt ep]
  have H:1+|height n p|≤5*sqrt E:=by rw [abs_of_nonneg (show 0≤height n p from sqrt_nonneg _)];linarith
  have five:(5:ℝ)^r≤(5:ℝ)^(6:ℕ):=by
    simpa only [Real.rpow_natCast] using (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤5) (show r≤((6:ℕ):ℝ) by exact r6))
  have high:E^(r/2)≤(ell p)^(r/2)+(1+log ↑n)^(r/2):=by
    by_cases e:ell p≤1+log n
    · dsimp only [E]; rw [max_eq_right e];exact le_add_of_nonneg_left (rpow_nonneg (by linarith) _)
    · dsimp only [E]; rw [max_eq_left (le_of_not_ge e)];exact le_add_of_nonneg_right (rpow_nonneg (by linarith) _)
  calc _≤(5*sqrt E)^r:=rpow_le_rpow (by positivity) H r0
       _=5^r*E^(r/2):=by rw [mul_rpow (by norm_num) (sqrt_nonneg _),sqrt_eq_rpow,←rpow_mul ep];ring_nf
       _≤_:=mul_le_mul five high (rpow_nonneg ep _) (by norm_num)

/-- Every finite power of 1+log n multiplied by any negative power of n
vanishes, including the nonintegral exponents in the moment bound. -/
theorem logRate (r t:ℝ)(r0:0≤r)(tp:0<t):
    Tendsto (fun n:ℕ=>(1+log (n:ℝ))^r/(n:ℝ)^t) atTop (𝓝 0):=by
  have sub: (fun x:ℝ=>(Real.log x)^r)=o[atTop](fun x:ℝ=>x^t):=isLittleO_log_rpow_rpow_atTop r tp
  have main:=sub.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have dom:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have pos:∀ᶠ n:ℕ in atTop,1≤log (n:ℝ):=dom.eventually_ge_atTop 1
  have e:∀ᶠ n:ℕ in atTop,0≤(1+log (n:ℝ))^r/(n:ℝ)^t ∧
      (1+log (n:ℝ))^r/(n:ℝ)^t≤2^r*((log (n:ℝ))^r/(n:ℝ)^t):=by
    filter_upwards [pos] with n hn
    have le:1+log (n:ℝ)≤2*log n:=by linarith
    have pw:=(rpow_le_rpow (show 0≤1+log (n:ℝ) by linarith) le r0)
    rw [mul_rpow (by norm_num) (by linarith : 0≤log (n:ℝ))] at pw
    refine ⟨div_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg (Nat.cast_nonneg _) _),?_⟩
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right pw (rpow_nonneg (Nat.cast_nonneg _) _)
  apply squeeze_zero' (e.mono fun _ h=>h.1) (e.mono fun _ h=>h.2)
  simpa only [mul_zero] using main.const_mul ((2:ℝ)^r)

end SelfNormalized.IndependentExpansion
