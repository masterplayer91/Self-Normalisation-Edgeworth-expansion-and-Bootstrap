import PopulationInterpretation
import MarginFixed
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments RowCoefficient PopulationAssembly MeasureTheory Real Matrix
open scoped BigOperators Matrix

/-- Both displayed branches of Theorem 2.1 use the same class constants and
the same projected Cramér rank. -/
theorem theorem_2_1_main {q M κ K b ρ:ℝ}(hq:3≤q)(lq:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ b ρ→
    let u:=(ell p)^3/(n:ℝ)
    let bq:=tailScale n p q
    twoTermError P A n≤C*(u+bq*(logCut (bq+u))^(q+1)) ∧
    ((∀i j k,third P i j k=0)→twoTermError P A n≤C*(bq*(logCut bq)^(q+1))):=by
  obtain ⟨C1,S1,cp1,sp1,h1⟩:=two_term hq lq M0 kp Kp bp r0 r1
  obtain ⟨C2,S2,cp2,sp2,h2⟩:=two_term_zero hq lq M0 kp Kp bp r0 r1
  refine ⟨max C1 C2,max S1 S2,cp1.trans_le (le_max_left ..),sp1.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A std mom sp fac gap u bq
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have lg:0≤1+log (n:ℝ):=by linarith [log_nonneg n1]
  have restrictG {t:ℝ} (ht:t≤max S1 S2):projectedGap P ⌈t*(1+log n)⌉₊ b ρ:=
    fun J j1 j2=>gap J j1 (j2.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right ht lg)))
  have el:0≤ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have u0:0≤u:=by dsimp [u];positivity
  have b0:0≤bq:=by dsimp [bq,tailScale];positivity
  have log0(t:ℝ):0≤logCut t:=by unfold logCut;linarith [le_max_left (0:ℝ) (log t⁻¹)]
  constructor
  · exact (h1 n p hn hp P A std mom sp fac (restrictG (le_max_left ..))).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (add_nonneg u0 (mul_nonneg b0 (rpow_nonneg (log0 _) _))))
  · intro zero
    exact (h2 n p hn hp P A std mom sp fac (restrictG (le_max_right ..)) zero).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg b0 (rpow_nonneg (log0 _) _)))

/-- The full displayed uniform remainder, and all the structural claims of Theorem 2.5.
The polynomial, its moment budget and the signed measure here are those used in expansion. -/
theorem theorem_2_5 (s:ℕ)(ss:2≤s){δ M κ K b ρ:ℝ}(dp:0<δ)(dq:δ≤1)(m0:0≤M)(kp:0<κ)(Kp:0<K)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    HighOrderRemainder s δ M κ K b ρ ∧
    ∀p:ℕ,∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),standardRows P→spectralBounds P κ K→
      (∀i j,(∑l,A i l*A j l)=correl P i j)→∀j:ℕ,j<s→
      (∃W:MvPolynomial (Fin p) ℝ,W.totalDegree≤3*j ∧
        Integrable (fun x=>MvPolynomial.eval x W) (ProjectedSandwich.factorLaw A) ∧
        ∀B:Set (Vec p),MeasurableSet B→signedCoefficient P A B s j=
          ∫x in B,MvPolynomial.eval x W ∂ProjectedSandwich.factorLaw A) ∧
      (∀B:Set (Vec p),signedCoefficient P A ((fun x:Vec p=> -x) ⁻¹' B) s j=
        (-1:ℝ)^j*signedCoefficient P A B s j) ∧
      (∀Q:RowLaw p,MomentJets.agreement (j+2) P Q→∀B:Set (Vec p),
        signedCoefficient P A B s j=signedCoefficient Q A B s j):=
  ⟨higher_order s ss dp dq m0 kp Kp bp r0 r1,
   fun _ P A std sp fac j _=>coefficient_structure P A kp Kp std sp fac s j⟩
end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.theorem_2_1_main
#print axioms SelfNormalized.Manuscript.theorem_2_5
