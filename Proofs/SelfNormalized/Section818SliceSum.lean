import SelfNormalized.Section818SliceMass
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1500000
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t d : ℝ}

theorem rank_slices (fm:Measurable f) (gm:Measurable (Function.uncurry G))
    (low:∀x,-1≤f x) (high:∀x,f x≤1) (an:0≤a) (ad:a+d≤1)
    (rp:0<r) (ln:0≤L) (dr:r≤d) {S E:Set Ω} (sm:MeasurableSet S) (se:S⊆E)
    (pass:∀x∈S,a+r≤position μ f x → strict ξ f G x≤a)
    (bound:slices μ ξ f G E a r L d):
    μ.real S≤a+(1+2*L)*r:=by
  let Z:=fun t:ℝ=>∫x in S,1-fill μ f (a+t) x ∂μ
  have layer(t:ℝ)(tr:r≤t)(td:t≤d)(dy:∃k:ℕ,t=(2:ℝ)^k*r):
      Z t ≤ L*r^2/t + (if 2*t≤d then Z (2*t) else 0):=by
    have tp:=rp.trans_le tr
    obtain ⟨wi,wn,supp,_⟩:=slice_mass μ f fm low high an ad tp td
    have pr:=price_weight μ ξ f G fm gm high tp (by linarith : a+t≤1)
      wi wn supp sm se (fun x hx q=>pass x hx ((add_le_add le_rfl tr).trans q)) (bound t dy td)
    split_ifs with cont
    · have eq:Z t=(∫x in S,sliceWeight μ f a d t x ∂μ)+Z (2*t):=by
        unfold Z
        have i₂:Integrable (fun x=>1-fill μ f (a+2*t) x) μ := (integrable_const _).sub (fill_int μ f fm (a+2*t))
        rw [←integral_add wi.integrableOn i₂.integrableOn]
        apply integral_congr_ae;filter_upwards with x
        simp only [sliceWeight,if_pos cont];ring
      rw [eq]
      exact add_le_add pr le_rfl
    · rw [add_zero]
      simpa only [Z,sliceWeight,if_neg cont] using pr
  have total(j:ℕ)(t:ℝ)(tr:r≤t)(td:t≤d)(dy:∃k:ℕ,t=(2:ℝ)^k*r)
      (cap:d<(2:ℝ)^j*t) : Z t≤2*L*r^2/t:=by
    induction j generalizing t with
    | zero =>
      rw [pow_zero,one_mul] at cap;exact False.elim ((not_le.mpr cap) td)
    | succ j ih =>
      refine (layer t tr td dy).trans ?_
      have tp:=rp.trans_le tr
      split_ifs with cont
      · obtain ⟨k,hk⟩:=dy
        have dy':∃l:ℕ,2*t=(2:ℝ)^l*r:=⟨k+1,by rw [hk,pow_succ',mul_assoc]⟩
        have h:=ih (2*t) (by linarith) cont dy' (by rw [pow_succ,mul_assoc] at cap;exact cap)
        exact (add_le_add le_rfl h).trans_eq (by field_simp;ring)
      · rw [add_zero]
        apply div_le_div_of_nonneg_right _ tp.le
        linarith only [mul_nonneg ln (sq_nonneg r)]
  obtain ⟨j,jh⟩:=pow_unbounded_of_one_lt (d/r) (by norm_num:(1:ℝ)<2)
  have z:=total j r le_rfl dr ⟨0,by simp⟩ ((div_lt_iff₀ rp).mp jh)
  have b:=fill_int μ f fm (a+r)
  have bu:a+r≤1:=by linarith
  have bp:0<a+r:=by positivity
  have fi:(∫x in S,fill μ f (a+r) x ∂μ)≤a+r:=
    (setIntegral_le_integral b (ae_of_all _ fun x=>(fill_mem μ f fm low high bp bu x).1)).trans_eq
      (fill_mean μ f fm low high bp bu)
  unfold Z at z
  rw [integral_sub (integrable_const _) b.integrableOn,setIntegral_const,smul_eq_mul,mul_one,
      show 2*L*r^2/r=2*L*r by field_simp;ring] at z
  linarith only [z,fi]

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
