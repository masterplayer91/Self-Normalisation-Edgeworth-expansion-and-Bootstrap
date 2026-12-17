import SelfNormalized.Section827SymmetryDesign
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

theorem path_damping_finite (P:RowLaw p) (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1):
    ∃ c B:ℝ, 0<c ∧ 0<B ∧ ∀ n:ℕ, ∀[NeZero n],
      (Measure.pi (fun _ : Fin n => (P:Measure (Fin p→ℝ)))).real
        {x | ¬PathDamping (rawFeature p 4) c x} ≤ B/(n:ℝ)^2:=by
  obtain ⟨c,r,N,cp,rp,h⟩:=path_damping_design P gap bp ru
  let B:=(liftDim p 4:ℝ)^2 * (2*expCost r 2)
  have bn : 0≤B:=by have:=expCost_pos rp 2; unfold B;positivity
  refine ⟨c,1+(N:ℝ)^2+B,cp,by positivity,?_⟩
  intro n inst
  let Q:=Measure.pi (fun _ : Fin n => (P:Measure (Fin p→ℝ)))
  by_cases large:N≤n
  · have rare:Q.real {x|¬ PathDamping (rawFeature p 4) c x} ≤ B/(n:ℝ)^2:=by
      refine (h n large).trans ?_
      have z:exp (-r*n)≤expCost r 2/(n:ℝ)^2:= by
        simpa using exp_to_power rp 0 2 n
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (by norm_num:(0:ℝ)≤2))
        (sq_nonneg (liftDim p 4:ℝ))).trans_eq (by unfold B;ring)
    exact rare.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
  letI : IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  refine (measureReal_le_one (μ:=Q)).trans ((one_le_div (by positivity)).mpr ?_)
  exact (pow_le_pow_left₀ np.le (Nat.cast_le.mpr (le_of_not_ge large)) 2).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right bn))

theorem regular_scatter (P:RowLaw p) (hm:momentBound P 6 M)
    (dp:0<D) (ep:0<η):
    ∃A:ℝ,0<A ∧ ∀ n:ℕ, ∀[NeZero n],
    (Measure.pi (fun _ : Fin n => (P:Measure (Fin p→ℝ)))).real
        {x|¬(‖scatterEntry (normalizedRows x)-correl P‖≤min D (1/2) ∧
          1/(n:ℝ)^2≤η/(16*(p:ℝ)))}≤A/(n:ℝ)^2:=by
  obtain ⟨B,bpos,close⟩:=scatter_close P hm (lt_min dp (by norm_num:0<(1:ℝ)/2))
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  refine ⟨B+16*p/η,by positivity,?_⟩
  intro n _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let Q:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
  letI:IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  by_cases e:1/(n:ℝ)^2≤η/(16*(p:ℝ))
  · refine le_trans (measureReal_mono (μ:=Q) ?_) ((close n (NeZero.pos _)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg (n:ℝ))))
    intro x bad hit
    exact bad ⟨hit,e⟩
  refine (measureReal_le_one (μ:=Q)).trans ((one_le_div (by positivity)).mpr ?_)
  have r:=(div_lt_div_iff₀ (by positivity) (by positivity)).mp (lt_of_not_ge e)
  have z:(n:ℝ)^2≤16*(p:ℝ)/η:=(le_div_iff₀ ep).mpr (by linarith)
  exact z.trans (le_add_of_nonneg_left bpos.le)

#print axioms path_damping_finite
#print axioms regular_scatter

end SelfNormalized.TwoRunBounds
end
