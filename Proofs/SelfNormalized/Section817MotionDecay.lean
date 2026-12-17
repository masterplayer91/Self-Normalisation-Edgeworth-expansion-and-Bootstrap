import SelfNormalized.Section817Spectrum
import SelfNormalized.Section817OneRow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open Section813
open SelfNormalized.Specification (projectedGap)
variable {p k m n:ℕ}
variable {P:ProbabilityMeasure (Vec p)} {L b ρ coeff:ℝ} {h:Vec p→ℝ}

def freqBand (n:ℕ) (L b ρ coeff:ℝ) (t:Vec k) : Prop :=
  2*b*(|coeff/n| *(1+L)) ≤ cushion ρ * √(energy t/n) ∧ |coeff/n| *(1+L) ≤ cushion ρ

theorem band_zero (n:ℕ) (ru:ρ<1) (t:Vec k) (L b:ℝ) : freqBand n L b ρ 0 t := by
  have c:0≤cushion ρ:=by unfold cushion;linarith
  simp only [freqBand,zero_div,abs_zero,zero_mul,mul_zero]
  exact ⟨mul_nonneg c (sqrt_nonneg _),c⟩

theorem shifted_gap (cr:projectedGap P m b ρ) (sc:Score P h L) (J:Fin k ↪ Fin p)
    (kp:0<k) (km:k≤m) (s:ℝ) (t:Vec k) {ε:ℝ} (he:ε^2=1)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (ok:freqBand n L b ρ coeff t) :
    ‖mean P (modulate (perturb h (imag coeff/n)) (rowMode n ε J s t))‖ ≤
       1-contraction b ρ*min 1 (energy t/n) := by
  let u:=linear n ε t
  let v:=quadPart n s t
  let f:=projection J u v
  have fm:Measurable f:=by unfold f projection;fun_prop
  let g:=fun y=>f y+(coeff/n)*h y
  have gm:Measurable g:=fm.add (sc.meas.const_mul _)
  have id:mean P (modulate (perturb h (imag coeff/n)) (rowMode n ε J s t)) =
      chf ((P:Measure (Vec p)).map g) 1:=by
    have q:Measurable (fun t:ℝ=>Complex.exp (↑((1:ℝ)*t)*Complex.I)):=by fun_prop
    rw [chf,integral_map gm.aemeasurable q.aestronglyMeasurable]
    unfold mean
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [modulate,perturb,g,f,u,v]
    rw [row_identity,←Complex.exp_add]
    congr 1
    simp only [imag,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_one];ring
  rw [id]
  have dn:=div_nonneg (e_non t) (Nat.cast_nonneg n)
  rcases dn.eq_or_lt with l|l
  · rw [←l,min_eq_right zero_le_one,mul_zero,sub_zero]
    haveI:IsProbabilityMeasure ((P:Measure (Vec p)).map g):=isProbabilityMeasure_map gm.aemeasurable
    exact unit_int _ _ (fun _=>(Complex.norm_exp_ofReal_mul_I _).le)
  have uv:energy u=energy t/n:=energy_linear n he t
  have hcr(r:ℝ) (hr:b≤|r| *√(energy t/n)): ‖chf ((P:Measure (Vec p)).map f) r‖≤ρ:=
    project_chf cr J kp km u v r (by rwa [uv]) bp
  have e:=gap_shift sc fm bp rn ru (sqrt_pos.mpr l) hcr ok.1 ok.2
  rw [sq_sqrt dn] at e
  exact e

def roll (b ρ:ℝ) (n:ℕ) (t:Vec k):=exp (-(contraction b ρ/2*min (n:ℝ) (energy t)))

theorem many (nn:4≤n) (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (t:Vec k)
    {r:ℝ} (r0:0≤r) (h:r≤1-contraction b ρ*min 1 (energy t/n)) :
    r^(n-2)≤roll b ρ n t := by
  have cp:=contraction_pos bp rn ru
  have n4:(4:ℝ)≤n:=by exact_mod_cast nn
  have np:0<(n:ℝ):=by linarith
  have k0:=e_non t
  have id:min 1 (energy t/n)=min (n:ℝ) (energy t)/n:=by
    rw [←min_div_div_right np.le,div_self np.ne']
  have u:=h.trans (show _≤exp (-(contraction b ρ*min 1 (energy t/n))) by
    linarith [add_one_le_exp (-(contraction b ρ*min 1 (energy t/n)))])
  refine (pow_le_pow_left₀ r0 u (n-2)).trans ?_
  rw [←exp_nat_mul,roll,exp_le_exp,id,Nat.cast_sub (by omega),Nat.cast_ofNat]
  field_simp
  rw [div_le_div_iff₀ np (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr n4)
    (mul_nonneg cp.le (le_min np.le k0))]


theorem damping (nn:4≤n) (cr:projectedGap P m b ρ) (sc:Score P h L)
    (J:Fin k ↪ Fin p) (kp:0<k) (km:k≤m) (s:ℝ) (t:Vec k)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (ok:freqBand n L b ρ coeff t) :
    fadeRow n P h (imagVec t) s J (imag coeff)^(n-2)≤roll b ρ n t ∧
    envelope P (F n (imagVec t) s J) (perturb h (imag coeff/n))^(n-2)≤roll b ρ n t := by
  let f:=F n (imagVec t) s J
  let g:=NegF n (imagVec t) s J
  let u:=perturb h (imag coeff/n)
  let r:=1-contraction b ρ*min 1 (energy t/n)
  have hq {a:ℝ} (good:freqBand n L b ρ a t) :
      ‖mean P (modulate (perturb h (imag a/n)) f)‖≤r ∧
      ‖mean P (modulate (perturb h (imag a/n)) g)‖≤r:=by
    have plus:=shifted_gap cr sc J kp km s t (by norm_num:(1:ℝ)^2=1) bp rn ru good
    have minus:=shifted_gap cr sc J kp km s t (by norm_num:(-1:ℝ)^2=1) bp rn ru good
    rw [show rowMode n 1 J s t=f by funext y;simp [rowMode,f,F,EvenFit.plus]] at plus
    rw [show rowMode n (-1) J s t=g by funext y;simp [rowMode,g,NegF,EvenFit.minus]] at minus
    exact ⟨plus,minus⟩
  have eq₀(l:Vec p→ℂ):modulate (perturb h (imag 0/n)) l=l:=by
    funext y;simp [modulate,perturb,imag]
  have z:=hq (band_zero n ru t L b)
  rw [eq₀,eq₀] at z
  have e:=hq ok
  exact ⟨many nn bp rn ru t (attenuation_nn ..) (max_le (max_le z.1 z.2) (max_le e.1 e.2)),
    many nn bp rn ru t (le_max_of_le_left (norm_nonneg _)) (max_le z.1 e.1)⟩

end OrdinaryWildThreeHalves.EvenFit.Motion
