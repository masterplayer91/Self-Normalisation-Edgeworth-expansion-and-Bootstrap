import EmpiricalTwoBands
import Mathlib.Algebra.MvPolynomial.Monad
open MeasureTheory Real Finset MvPolynomial
open scoped BigOperators
noncomputable section
namespace SelfNormalized.PolynomialBandShift
abbrev V (p:ℕ):=Fin p→ℝ
abbrev E (p:ℕ):=Fin p→₀ℕ
abbrev Poly (p:ℕ):=MvPolynomial (Fin p) ℝ
def shift {p} (m:V p):Poly p→ₐ[ℝ]Poly p:=bind₁ (fun i=>X i+C (m i))
theorem undo {p}(P:Poly p)(m:V p):shift (-m) (shift m P)=P:=by
  simp [shift,bind₁_bind₁,bind₁_X_right,bind₁_C_right,add_assoc,bind₁_X_left]
theorem shift_eval {p}(P:Poly p)(m x:V p):eval x (shift m P)=eval (x+m) P:=by
  change aeval x (bind₁ _ P)=aeval (x+m) P
  rw [aeval_bind₁];simp
  rfl
theorem continuous_shift_coeff {p}(P:Poly p)(s:E p):
    Continuous (fun m:V p=>coeff s (shift m P)):=by
  classical
  induction P using MvPolynomial.induction_on generalizing s with
  | C a=> simp only [shift,bind₁_C_right];exact continuous_const
  | add P Q iP iQ=>simpa only [map_add,coeff_add] using (iP s).add (iQ s)
  | mul_X P i ih=>
    simp only [map_mul,shift,bind₁_X_right,mul_add,coeff_add,coeff_mul_X',mul_comm _ (C _),coeff_C_mul]
    split
    · exact (ih _).add ((continuous_apply i).mul (ih s))
    · exact continuous_const.add ((continuous_apply i).mul (ih s))

def deg {p}(s:E p):ℕ:=s.sum fun _ j=>j
private theorem degree_shift_monomial {p}(m:V p)(s:E p)(c:ℝ):
    (shift m (monomial s c)).totalDegree≤deg s:=by
  classical
  rw [monomial_eq,map_mul]
  rw [show shift m (C c)=C c by simp [shift,bind₁_C_right]]
  change ((C c)*(shift m (s.prod (fun i v=>X i^v)))).totalDegree≤deg s
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C,zero_add,Finsupp.prod,map_prod,map_pow,shift,bind₁_X_right]
  apply (totalDegree_finset_prod ..).trans
  apply Finset.sum_le_sum;intro i hi
  have bd:(X i+C (m i):Poly p).totalDegree≤1:=(totalDegree_add ..).trans (by simp)
  exact (totalDegree_pow ..).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (s i) bd)

theorem shift_degree {p}(P:Poly p)(m:V p):(shift m P).totalDegree≤P.totalDegree:=by
  classical
  conv_lhs=>rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  exact (degree_shift_monomial m s _).trans (le_totalDegree hs)

/-- An enumeration of the distinct nonconstant monomials of total degree at most d.
The numbering of coordinates is arbitrary. -/
structure Frame (p k d:ℕ) where
  ex : Fin k→E p
  inj : Function.Injective ex
  pos : ∀ i,ex i ≠ 0
  bound : ∀i,deg (ex i)≤d
  complete : ∀s:E p,s≠0→deg s≤d→∃i,ex i=s

def polynomial {p k d}(F:Frame p k d)(t:V k):Poly p:=∑i,monomial (F.ex i) (t i)
def projected {p k d}(F:Frame p k d)(P:Poly p):V k:=fun i=>coeff (F.ex i) P
def shiftFreq {p k d}(F:Frame p k d)(m:V p)(t:V k):V k:=projected F (shift m (polynomial F t))
theorem poly_degree {p k d}(F:Frame p k d)(t:V k):(polynomial F t).totalDegree≤d:=by
  apply totalDegree_finsetSum_le;intro i _
  exact (totalDegree_monomial_le _ _).trans (F.bound i)
theorem coeff_poly {p k d}(F:Frame p k d)(t:V k)(s:E p):
    coeff s (polynomial F t)=∑i,if F.ex i=s then t i else 0:=by
  classical
  simp only [polynomial,coeff_sum,coeff_monomial]
theorem projected_poly {p k d}(F:Frame p k d)(t:V k):projected F (polynomial F t)=t:=by
  classical
  funext i
  change coeff (F.ex i) (polynomial F t)=t i
  rw [coeff_poly];simp [F.inj.eq_iff]
theorem recover {p k d}(F:Frame p k d)(P:Poly p)(hd:P.totalDegree≤d):
    polynomial F (projected F P)+C (coeff 0 P)=P:=by
  classical
  ext s
  rw [coeff_add,coeff_poly,coeff_C]
  by_cases z:s=0
  · subst s;simp [F.pos]
  simp only [if_neg (Ne.symm z),if_neg z,add_zero]
  by_cases ss:s∈P.support
  · obtain ⟨j,rfl⟩:=F.complete s z ((le_totalDegree ss).trans hd)
    simp [F.inj.eq_iff,projected]
  · rw [not_mem_support_iff.mp ss]
    apply sum_eq_zero;intro i _
    split_ifs with h
    · simpa [projected,h] using not_mem_support_iff.mp ss
    · rfl
theorem inverse_freq {p k d}(F:Frame p k d)(m:V p)(t:V k):
    shiftFreq F (-m) (shiftFreq F m t)=t:=by
  let Q:=shift m (polynomial F t)
  have rep:=recover F Q ((shift_degree ..).trans (poly_degree ..))
  have eq:=congrArg (shift (-m)) rep
  rw [map_add,show shift (-m) (C (coeff 0 Q))=C (coeff 0 Q) by simp [shift,bind₁_C_right]] at eq
  change _=shift (-m) (shift m (polynomial F t)) at eq
  rw [undo] at eq
  funext i
  have E:=congrArg (coeff (F.ex i)) eq
  have p:=congrFun (projected_poly F t) i
  simpa [shiftFreq,projected,Q,coeff_add,coeff_C,F.pos i,Ne.symm (F.pos i)] using E.trans p
end SelfNormalized.PolynomialBandShift
