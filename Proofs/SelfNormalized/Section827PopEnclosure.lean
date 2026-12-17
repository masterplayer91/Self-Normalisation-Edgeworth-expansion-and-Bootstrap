import SelfNormalized.Section827PopBracket
import SelfNormalized.Section827SymmetryKernel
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

/-- Unconditional population enclosure of the actual raw rank CDF, uniform in
the central level. Neither the Fourier prediction nor the deterministic chart
origin depends on the observed sample. This does not identify the leading
bias coefficients of these two Fourier integrals. -/
theorem population_rank_enclosure (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η):
    ∃(C:ℝ) (χ:ScatterSpace p→ℝ),0<C ∧ ∀n:ℕ, ∀ [NeZero n],
    ∃(w:NumSpace p→ℂ) (d₀:Rows n p),Continuous w ∧ (∀s,‖w s‖≤1) ∧ (∀s,w (-s)=w s) ∧
      Enclosure P w χ d₀ η C:=by
  obtain ⟨D,H,χ,dp,hn,ready⟩:=(pop_correlation P std hm sp).ready kp up ep
  obtain ⟨C,cp,tr⟩:=uniform_trial std (third_of_six P M hm) gap bp ru hn (scatterOrder p)
  obtain ⟨B,bpos,close⟩:=scatter_close P hm (show 0<D/3 by positivity)
  obtain ⟨T,tp,kern⟩:=symmetric_kernel_exists p
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let R:=T+C+(B+16*p/η)
  have rp:0<R:=by unfold R;positivity
  refine ⟨R,χ,rp,?_⟩
  intro n _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rcases le_or_gt 1 (R/(n:ℝ)^2) with h|h
  · exact ⟨(fun _=>0),0,continuous_const,(fun _=>by simp),(fun _=>rfl),small_bracket P χ n h⟩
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
  exact ⟨w,d₀,q.wc,q.bd,sym,good_bracket q tp.le dp hd ep ready small (tr n) z⟩

#print axioms population_rank_enclosure
end SelfNormalized.TwoRunBounds.Pop
end
