import SelfNormalized.Section823Local
import SelfNormalized.Section823RunLocal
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


/-- A deterministic-width conditional bound is needed only on regular
designs. No estimate is required for a half containing a gross outlier. -/
def onRegular (P:RowLaw p) (C e:ℝ) (S:Rows k p → Rows l p → Prop)
    (g:Rows k p → Rows l p → ℝ):Prop:=
  ∀ᵐ x ∂sample P k,∀r:ℝ,0≤r → (sample P l).real {y| S x y ∧ |g x y|≤r} ≤ C*r+e

theorem regular_extension {S:Rows k p → Rows l p → Prop}
    {g G:Rows k p → Rows l p → ℝ} (co:1≤C) (en:0≤e)
    (h:onRegular P C e S g)
    (eq:∀x y,S x y → G x y=g x y)
    (away:∀x y,¬S x y → 1≤G x y) :
    fixedStrip P C e G:=by
  filter_upwards [h] with x hx
  intro r rn
  by_cases sm:r<1
  · refine (measureReal_mono ?_).trans (hx r rn)
    intro y hy
    change |G x y|≤r at hy
    by_cases ok:S x y
    · rw [eq _ _ ok] at hy
      exact ⟨ok,hy⟩
    exact (not_le_of_gt sm ((away _ _ ok).trans ((le_abs_self _).trans hy))).elim
  exact measureReal_le_one.trans (le_add_of_le_of_nonneg
    (one_le_mul_of_one_le_of_one_le co (not_lt.mp sm)) en)

theorem good_strip [NeZero k] [NeZero l] [NeZero (k+l)] (kl:k+l≤3*k) (lk:k+l≤3*l)
    (hm:momentBound P 6 M) (mn:0≤M) (co:1≤C) (ln:0≤L) (en:0≤e)
    {g:Rows (k+l) p → ℝ} (gm:Measurable g)
    {S:Set (Rows (k+l) p)} (sm:MeasurableSet S)
    (bad:(sample P (k+l)).real Sᶜ ≤ e)
    (first:onRegular P C e (fun x:Rows k p=>fun y:Rows l p=>Fin.append x y∈S)
      (fun x y=>g (Fin.append x y)))
    (second:onRegular P C e (fun y:Rows l p=>fun x:Rows k p=>Fin.append x y∈S)
      (fun y x=>g (Fin.append x y))) :
    (sample P (k+l)).real {x| |g x|≤L*sixthWidth x} ≤
      36*C*L*(1+p*M)/((k+l:ℕ):ℝ)^2+3*e:=by
  classical
  let G:=fun x:Rows (k+l) p=>if x∈S then g x else (1:ℝ)
  have m:Measurable G:=Measurable.ite sm gm measurable_const
  have b:(sample P (k+l)).real {x| |G x|≤L*sixthWidth x} ≤
      36*C*L*(1+p*M)/((k+l:ℕ):ℝ)^2+2*e:=by
    exact balanced_strip kl lk hm mn (zero_le_one.trans co) ln m
      (regular_extension co en first (fun x y h=>if_pos h)
        (fun x y h=>le_of_eq (if_neg h).symm))
      (regular_extension co en second (fun x y h=>if_pos h)
        (fun x y h=>le_of_eq (if_neg h).symm))
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add b bad).trans_eq (by ring)))
  intro x hx
  by_cases yes:x∈S
  · left;change |G x|≤_
    rw [show G x=g x from if_pos yes]
    exact hx
  exact Or.inr yes

end SelfNormalized.TwoRunBounds
