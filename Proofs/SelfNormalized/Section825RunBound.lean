import SelfNormalized.Section825RunFit
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

open SelfNormalized.Specification (momentBound)

variable [NeZero p] {η b ρ M:ℝ}

/-- Coverage reduction for the actual two-run rule. The interpolation
and all design exceptions are paid at n⁻². The two population estimates,
the deterministic brackets, and the moving strip are kept explicit. -/
theorem two_run_fourier_bound (P:RowLaw p) (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (hm:momentBound P 6 M) (ep:0<η) (eu:η<1/2):
    ∃ c K L:ℝ, 0<c ∧ 0<K ∧ 0<L ∧
    ∀ U:ℝ, 0<U → ∀m:ℕ,∃ C:ℝ,0<C ∧
    ∀{D J A B:ℝ}, 0<D → 0≤J → 0≤A → 0≤B →
    ∀n:ℕ,∀[NeZero n],∀a∈Icc η (1-η),
    ∀(h₀ h₁:Rows n p→ℝ→ℝ) (k₀ k₄ k₃₃ V E:ℝ),
    let Q:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
    let G:=B+C+J*scatterCost p K D
    let δ:=fitRadius η (A*scaleFactor K) G
    let R:=cutoffCost (A*scaleFactor K) G
    let h:=fun x=>h₀ x a+h₁ x a
    Measurable h →
    RowApproximation n (Q.real {x|rawRank x≤a}-a) k₀ k₄ k₃₃ V E →
    RowApproximation n (rankMove P a h) (-k₀) (-k₄) (-k₃₃) V E →
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a|≤
      ((1+p*M)/δ+L+3*V+2*|k₃₃|)/(n:ℝ)^2+4*E+
      Q.real {x|(∑i,normalizedSize x i^2)≤K ∧ sixthWidth x≤δ ∧
        ¬CubeFit c U m D J A B x η a (h₀ x) (h₁ x)}+
      Q.real {x | |rawRank x-(a-h x)|≤R*sixthWidth x}:=by
  obtain ⟨K,L,kp,lp,high⟩:=size_upper_rate P M hm
  obtain ⟨c,T,cp,tp,err⟩:=third_order_expansion P gap bp ru hm
  refine ⟨c,K,L+T,cp,kp,by positivity,?_⟩
  intro U up m
  obtain ⟨C,cp,exc⟩:=err U up m
  refine ⟨C,cp,?_⟩
  intro D J A B dp jn an bn n inst a cent h₀ h₁ k₀ k₄ k₃₃ V E Q G δ R h meas raw move
  have gn:0≤G:=add_nonneg (add_nonneg bn cp.le) (mul_nonneg jn (scatterCost_nn p kp.le D))
  have bound:=(fourier_failure P (c:=c) kp.le dp jn an η a B C U δ m h₀ h₁).trans
    (add_le_add (add_le_add (high n) (exc n)) le_rfl)
  have comp:=two_run_comparison P M hm ep eu cent
    (mul_nonneg an (scaleFactor_pos kp.le).le) gn h₀ h₁
  have pop:=bias_of_rows P a h meas raw move
  refine (abs_sub_le _ _ _).trans ((add_le_add comp pop).trans ?_)
  refine (add_le_add (add_le_add (add_le_add le_rfl bound) le_rfl) le_rfl).trans_eq ?_
  unfold δ R h Q G
  ring

#print axioms two_run_fourier_bound

end SelfNormalized.TwoRunBounds
end
