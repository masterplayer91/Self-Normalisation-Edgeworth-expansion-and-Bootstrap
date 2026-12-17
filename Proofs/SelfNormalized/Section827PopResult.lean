import SelfNormalized.Section827PopEven
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.Specification (correl spectralBounds)
variable [NeZero p] {κ η:ℝ}

/-- Uniform approximation of the actual population rank CDF by a single
unshifted, even Fourier integral. The prediction uses at most three omitted
rows, and the entire smoothing and interpolation error is paid at n⁻².
Identifying the bias polynomial in that integral is a separate step. -/
theorem population_even_expansion (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η≤1/2):
    ∃(C:ℝ) (χ:ScatterSpace p→ℝ),0<C ∧ ∀n:ℕ, ∀ [NeZero n],
    ∃(w:NumSpace p→ℂ) (d₀:Rows n p),Continuous w ∧ (∀s,‖w s‖≤1) ∧ (∀s,w (-s)=w s) ∧
      ∀t∈Icc η (1-η), |cdf P n t-evenValue P w χ d₀ t|≤C/(n:ℝ)^2:=by
  have ap:=damping_pos bp ru
  obtain ⟨D,H,V,χ,dp,hn,vp,ready,jets⟩:=(pop_correlation P std hm sp).ready_joint kp up ep eu ap
  obtain ⟨C,cp,tr⟩:=uniform_trial std (third_of_six P M hm) gap bp ru hn (scatterOrder p)
  obtain ⟨B,bpos,close⟩:=scatter_close P hm (show 0<D/3 by positivity)
  obtain ⟨T,tp,kern⟩:=symmetric_kernel_exists p
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let R:=T+C+(B+16*p/η)
  have rp:0<R:=by unfold R;positivity
  have pos:=slope_pos P ap vp
  refine ⟨R+slope P (damping b ρ) V,χ,add_pos rp pos,?_⟩
  intro n _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rcases le_or_gt 1 (R/(n:ℝ)^2) with h|h
  · refine ⟨(fun _=>0),0,continuous_const,(fun _=>by simp),(fun _=>rfl),?_⟩
    intro t _
    have z:evenValue P (fun _=>0) χ (0:Rows n p) t=0:=by
      simp [evenValue,translate,jetBand,boxProfile,scatterWeight,scatterTransform]
    have one:cdf P n t≤1:=measureReal_le_one
    rw [z,sub_zero,abs_of_nonneg (show 0≤cdf P n t from measureReal_nonneg)]
    exact one.trans (h.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right pos.le) (sq_nonneg _)))
  have lr:R<(n:ℝ)^2:=by simpa using (div_lt_iff₀ (by positivity)).mp h
  have small:1/(n:ℝ)^2≤η/(16*(p:ℝ)):=by
    have s:16*(p:ℝ)/η≤R:=by unfold R;linarith
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    linarith [(div_le_iff₀ ep).mp (s.trans lr.le)]
  have z:(sample P n).real (badScatter P n D)≤(B+16*p/η)/(n:ℝ)^2:=
    (close n (NeZero.pos n)).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have low:(sample P n).real (badScatter P n D)<1:=z.trans_lt (lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by unfold R;linarith) (sq_nonneg (n:ℝ))) h)
  obtain ⟨d₀,hd⟩:∃d₀:Rows n p,d₀∉badScatter P n D:=by
    by_contra! e
    have eq:badScatter P n D=Set.univ:=Set.eq_univ_of_forall e
    rw [eq,measureReal_univ_eq_one] at low
    exact (lt_irrefl _ low)
  obtain ⟨w,K,q,sym⟩:=kern n (NeZero.pos _)
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  have lip:=jets d₀ near w q.wc q.bd
  have enc:=good_bracket q tp.le dp hd ep ready small (tr n) z
  refine ⟨w,d₀,q.wc,q.bd,sym,?_⟩
  intro t ht
  exact centered std (third_of_six P M hm) gap bp ru vp lip ep sym small enc ht

#print axioms population_even_expansion
end SelfNormalized.TwoRunBounds.Pop
end
