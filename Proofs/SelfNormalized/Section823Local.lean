import SelfNormalized.Section823Halves
import SelfNormalized.Section823RunUniform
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


variable [NeZero p] {η a A B K:ℝ}

/-- Sufficient local estimates in the original row experiment.
Both fixed-width bounds refer to the *same* raw rank and the same
fitted correction, with one sample part held fixed at a time. -/
def LocalEstimates (P:RowLaw p) (k l:ℕ) (η a A B C E:ℝ):Prop:=
  let Q:=sample P (k+l)
  ∃(h₀ h₁:Rows (k+l) p → ℝ → ℝ) (D:ℝ),
    let h:=fun x=>h₀ x a+h₁ x a
    let g:=fun x=>rawRank x-(a-h x)
    Measurable h ∧
    Q.real {x|sixthWidth x ≤ fitRadius η A B ∧
      ¬ RankExpansion x η a (sixthWidth x) A B (h₀ x) (h₁ x)} ≤ E ∧
    fixedStrip P C E (fun x:Rows k p=>fun y:Rows l p=>g (Fin.append x y)) ∧
    fixedStrip P C E (fun y:Rows l p=>fun x:Rows k p=>g (Fin.append x y)) ∧
    |Q.real {x | rawRank x ≤ a} - (a + D/(k+l:ℕ))| ≤ E ∧
    |rankMove P a h + D/(k+l:ℕ)| ≤ E

def localCost (p:ℕ) (M A B C K:ℝ):=36*C*cutoffCost A B*(1+p*M)+2*K

theorem estimates_from_halves [NeZero k] [NeZero l] [NeZero (k+l)]
    (kl:k+l≤3*k) (lk:k+l≤3*l)
    (hm:momentBound P 6 M) (mn:0≤M) (cn:0≤C) (bn:0≤B) (kn:0≤K)
    (e:LocalEstimates P k l η a A B C (K*(logSize (k+l) p^3/(k+l:ℕ))^2)):
    RunEstimates P (k+l) η a A B (localCost p M A B C K*(logSize (k+l) p^3/(k+l:ℕ))^2):=by
  obtain ⟨h₀,h₁,D,meas,bad,fst,snd,raw,move⟩:=e
  have ln:0≤cutoffCost A B:=(cutoffCost_pos A bn).le
  let T:=36*C*cutoffCost A B*(1+p*M)
  have tn:0≤T:=by unfold T;positivity
  have q:K≤localCost p M A B C K:=by change K≤T+2*K;linarith
  have v:=mul_le_mul_of_nonneg_right q (sq_nonneg (logSize (k+l) p^3/(k+l:ℕ)))
  refine ⟨h₀,h₁,D,meas,bad.trans v,?_,raw.trans v,move.trans v⟩
  have eq:=balanced_strip kl lk hm mn cn ln
    (raw_rank_measurable.sub (measurable_const.sub meas)) fst snd
  refine eq.trans ?_
  have f:=mul_le_mul_of_nonneg_left (inverse_square_le_relaxed (k+l) p) tn
  rw [←mul_div_assoc,mul_one] at f
  unfold localCost
  rw [add_mul, mul_assoc (2:ℝ)]
  exact add_le_add f le_rfl

/-- The two-run coverage reduction using deterministic-width strips
conditional on each half, with no assumption on random-width strips. -/
theorem relaxed_from_halves (P:RowLaw p) (hm:momentBound P 6 M) (mn:0≤M)
    (ep:0<η) (eu:η<1/2) (an:0≤A) (bn:0≤B) (cn:0≤C) (kn:0≤K) (N:ℕ)
    (h:∀k l:ℕ,∀[NeZero k][NeZero l][NeZero (k+l)],N≤k+l → k≤l → l≤k+1 →
      ∀a∈Icc η (1-η), LocalEstimates P k l η a A B C (K*(logSize (k+l) p^3/(k+l:ℕ))^2)):
    ∃J:ℝ,0<J ∧ ∀n:ℕ,∀[NeZero n],
      uniformError P (twoRun (n:=n) runOneLaw runTwoLaw) η ≤ J*(logSize n p^3/n)^2:=by
  apply run_relaxed P hm ep eu an bn (max N 2) (localCost p M A B C K)
  intro n _ hn a ha
  obtain ⟨k,l,pk,pl,kl,lk,e⟩:
      ∃k l:ℕ,0<k ∧ 0<l ∧ k≤l ∧ l≤k+1 ∧ n=k+l:=
    ⟨n/2,n-n/2,by omega,by omega,by omega,by omega,by omega⟩
  letI:NeZero k:=⟨pk.ne'⟩
  letI:NeZero l:=⟨pl.ne'⟩
  letI:NeZero (k+l):=⟨(Nat.add_pos_left pk _).ne'⟩
  subst n
  exact estimates_from_halves (by omega) (by omega) hm mn cn bn kn
    (h k l (by omega) kl lk a ha)

#print axioms relaxed_from_halves
end SelfNormalized.TwoRunBounds
