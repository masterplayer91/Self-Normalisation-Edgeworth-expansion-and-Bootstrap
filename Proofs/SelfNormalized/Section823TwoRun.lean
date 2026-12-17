import SelfNormalized.Section823Regular
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one sample)
open WildTangentStrip (halves iid_halves_preserving recover_halves)
set_option maxHeartbeats 1600000
variable {n k l p : ℕ} {L C e M:ℝ} {P:RowLaw p}


variable [NeZero p] {η a A B K d U T:ℝ}

/-- Inputs to the rank expansion before either conditional quantile
has been taken. The two row comparisons are for the original law. -/
def AnalyticInputs (P:RowLaw p) (k l:ℕ) (η a K d A B C U E:ℝ):Prop:=
  let Q:=sample P (k+l)
  ∃ (h₀ h₁:Rows (k+l) p → ℝ → ℝ) (k₀ k₄ k₃₃:ℝ) (S:Set (Rows (k+l) p)),
    let h:=fun x=>h₀ x a+h₁ x a
    let g:=fun x=>rawRank x-(a-h x)
    let δ:=fitRadius η (A*scaleFactor K) (B+scatterCost p K d)
    Measurable h ∧ |k₃₃|≤U ∧
    RowApproximation (k+l) (Q.real {x | rawRank x ≤ a} - a) k₀ k₄ k₃₃ U E ∧
    RowApproximation (k+l) (rankMove P a h) (-k₀) (-k₄) (-k₃₃) U E ∧
    Q.real {x | (∑ i, normalizedSize x i ^ 2) ≤ K ∧ sixthWidth x ≤ δ ∧
        ¬ LocalExpansion x η a d A B (h₀ x) (h₁ x)} ≤ E ∧
    MeasurableSet S ∧ Q.real Sᶜ ≤ E ∧
    onRegular P C E (fun x:Rows k p=>fun y:Rows l p=>Fin.append x y∈S)
      (fun x y=>g (Fin.append x y)) ∧
    onRegular P C E (fun y:Rows l p=>fun x:Rows k p=>Fin.append x y∈S)
      (fun y x=>g (Fin.append x y))

/-- A bound that reduces both experiments to deterministic-width
estimates and row omission expansions. -/
theorem local_to_point (P:RowLaw p) (hm:momentBound P 6 M) (mn:0≤M)
    (ep:0<η) (eu:η<1/2) :
    ∃K:ℝ,0<K ∧ ∀{d A B C U:ℝ},0<d → 0≤A → 0≤B → 1≤C → 0≤U →
    ∃J:ℝ,0<J ∧ ∀ (k l:ℕ)[NeZero k][NeZero l][NeZero (k+l)],
    k+l≤3*k → k+l≤3*l → ∀a∈Icc η (1-η), ∀E:ℝ,0≤E →
    AnalyticInputs P k l η a K d A B C U E →
    |coverage P (twoRun (n:=k+l) runOneLaw runTwoLaw) a-a|≤J/((k+l:ℕ):ℝ)^2+8*E:=by
  obtain ⟨K,L,kp,lp,base⟩:=two_run_local_bound P M hm ep eu
  refine ⟨K,kp,?_⟩
  intro d A B C U dp an bn co un
  let δ:=fitRadius η (A*scaleFactor K) (B+scatterCost p K d)
  let R:=cutoffCost (A*scaleFactor K) (B+scatterCost p K d)
  have cp:0<C:=zero_lt_one.trans_le co
  have sn:0≤B+scatterCost p K d:=add_nonneg bn (scatterCost_nn p kp.le d)
  have sp:0<scaleFactor K:=scaleFactor_pos kp.le
  have rp:0<R:=cutoffCost_pos _ sn
  have hp:0<δ:=fitRadius_pos ep (by positivity) sn
  refine ⟨(1+p*M)/δ+L+5*U+36*C*R*(1+p*M),by positivity,?_⟩
  intro k l _ _ _ kl lk a ha E en h
  obtain ⟨h₀,h₁,k₀,k₄,k₃₃,S,meas,hu,raw,signed,bad,sm,ex,left,right⟩:=h
  have price:=base dp an bn (k+l) a ha h₀ h₁ k₀ k₄ k₃₃ U E meas raw signed
  have strip:=good_strip kl lk hm mn co rp.le en
    (raw_rank_measurable.sub (measurable_const.sub meas)) sm ex left right
  have b:=price.trans (add_le_add (add_le_add le_rfl bad) strip)
  refine b.trans ?_
  apply le_trans (b:=((1+p*M)/δ+L+3*U+2*U)/((k+l:ℕ):ℝ)^2 + 4*E +
        E + (36*C*R*(1+p*M)/((k+l:ℕ):ℝ)^2+3*E))
  · exact add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right (by
      change (1+p*M)/δ+L+3*U+2*|k₃₃|≤_;linarith only [hu]) (sq_nonneg _)) le_rfl) le_rfl) le_rfl
  exact le_of_eq (by ring)

def RelaxedTwoRun (P:RowLaw p) (η:ℝ):Prop:=
  ∃J:ℝ,0<J ∧ ∀n:ℕ,∀[NeZero n],
    uniformError P (twoRun (n:=n) runOneLaw runTwoLaw) η ≤ J*(logSize n p^3/n)^2

/-- The fixed-p target follows if the remaining analytic estimates
hold with constants uniform over the central levels. -/
theorem two_run_reduction (P:RowLaw p) (hm:momentBound P 6 M) (mn:0≤M)
    (ep:0<η) (eu:η<1/2) :
    ∃K:ℝ,0<K ∧ ∀{d A B C U T:ℝ},0<d → 0≤A → 0≤B → 1≤C → 0≤U → 0≤T →
    ∀N:ℕ,(∀k l:ℕ,∀[NeZero k][NeZero l][NeZero (k+l)],N≤k+l → k≤l → l≤k+1 →
      ∀a∈Icc η (1-η), AnalyticInputs P k l η a K d A B C U
        (T*(logSize (k+l) p^3/(k+l:ℕ))^2)) → RelaxedTwoRun P η:=by
  obtain ⟨K,kp,h⟩:=local_to_point P hm mn ep eu
  refine ⟨K,kp,?_⟩
  intro d A B C U T dp an bn co un tn N g
  obtain ⟨J,jp,b⟩:=h dp an bn co un
  refine ⟨(max N 2:ℕ)^2+J+8*T,by positivity,?_⟩
  intro n _
  have non:(Icc η (1-η)).Nonempty:=⟨η,le_rfl,by linarith⟩
  apply csSup_le (non.image _)
  rintro _ ⟨a,ha,rfl⟩
  by_cases small:n≤max N 2
  · refine (run_small P ep ha small).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by linarith) (inverse_square_le_relaxed n p) (by positivity) (by positivity)
  obtain ⟨k,l,pk,pl,kl,lk,e⟩:
      ∃k l:ℕ,0<k ∧ 0<l ∧ k≤l ∧ l≤k+1 ∧ n=k+l:=
    ⟨n/2,n-n/2,by omega,by omega,by omega,by omega,by omega⟩
  letI:NeZero k:=⟨pk.ne'⟩
  letI:NeZero l:=⟨pl.ne'⟩
  letI:NeZero (k+l):=⟨(Nat.add_pos_left pk _).ne'⟩
  subst n
  have ineq:=b k l (by omega) (by omega) a ha _ (by positivity:0≤T*(logSize (k+l) p^3/(k+l:ℕ))^2)
    (g k l (by omega) kl lk a ha)
  refine ineq.trans ?_
  rw [div_eq_mul_one_div J,add_mul _ (8*T),mul_assoc (8:ℝ)]
  exact add_le_add (mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) (inverse_square_le_relaxed _ _)
    (by positivity) (by positivity)) le_rfl

#print axioms two_run_reduction

end SelfNormalized.TwoRunBounds
