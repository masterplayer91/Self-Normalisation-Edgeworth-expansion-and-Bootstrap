import SelfNormalized.Section839IntPopFlip
import SelfNormalized.Section839IntPopRestore
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 1200000

open Set EvenFit.Moving
variable {f:Vec p→ℝ}
set_option maxHeartbeats 2500000


def flipPrice (M A L r u ρ:ℝ) :=
  let T:=profileCost (L*r) A u ρ
  (T+T)*(5*markCost A (L*r) (L^2)+2*(L+1)*markCost (M+1) (L*r) (L^2)+1)

theorem flipPrice_nn (mn:0≤M) (an:0≤A) (ln:0≤L) (ru:ρ<1):
    0≤flipPrice M A L r u ρ:=by
  have tp:=profileCost_pos (L:=L*r) (u:=u) an ru
  unfold flipPrice markCost
  positivity

theorem flip_scalar [NeZero n] [NeZero p] (mn:0≤M) (an:0≤A) (ln:0≤L) (ru:ρ<1)
    (ss:|s|≤L*√(logSize n p)) :
    let D:=logSize n p
    let T:=profileCost (L*r) A u ρ
    let β:=D*(markCost A (L*r) (L^2)*(D/n))
    let C:=markCost (M+1) (L*r) (L^2)*(D/n)
    (T+T)*(5*β+2*(|s|+0+1)*C+D^2/n) ≤ flipPrice M A L r u ρ * (D^2/n):=by
  intro D T β C
  have dn:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  have tp:0<T:=profileCost_pos an ru
  have cn:0≤C:=by unfold C markCost; positivity
  have hl:√D≤D:= (sqrt_le_iff).mpr ⟨dp.le,by nlinarith⟩
  have hi:|s|+0+1≤(L+1)*D:=by
    have:=ss.trans (mul_le_mul_of_nonneg_left hl ln)
    linarith only [this,dn]
  have z:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (show (0:ℝ)≤2 by norm_num)) cn
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl z) le_rfl)
    (add_nonneg tp.le tp.le)).trans_eq ?_
  unfold T β C flipPrice
  ring

theorem flip_union_scalar [NeZero n] [NeZero p] {E:Fin p→Set (Rows n p)}
    (P:ProbabilityMeasure (Vec p)) (hn:0≤H) (cn:0≤C)
    (hp:(p:ℝ)*H≤K*densityScale p)
    (h:∀j,(Base.sample P n).real (E j) ≤ H*(C*(logSize n p^2/n))) :
    (Base.sample P n).real (⋃j,E j) ≤ 3*K*C*(logSize n p^3/n):=by
  have dn:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  have qp:0<densityScale p:=by unfold densityScale;positivity
  have kn:=nonneg_of_mul_nonneg_left ((mul_nonneg (Nat.cast_nonneg _) hn).trans hp) qp
  have top:densityScale p≤3*logSize n p:=(densityScale_bound (le_refl _)).trans
    (mul_le_mul_of_nonneg_left ((sqrt_le_iff).mpr ⟨dp.le,by nlinarith⟩) (by norm_num))
  have j:=(measureReal_iUnion_fintype_le E).trans (sum_le_sum (s:=univ) (fun j _=>h j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at j
  refine (j.trans (mul_le_mul_of_nonneg_right
    (hp.trans (mul_le_mul_of_nonneg_left top kn)) (by positivity))).trans_eq ?_
  ring

#print axioms flip_scalar
#print axioms flip_union_scalar



variable [NeZero n] [NeZero p]

def flipEvent (n:ℕ) (Y:Vec p→ℝ) (s r:ℝ) :=
  {x:Rows n p|∃j, (∀i,|x i j|≤r*√n/√(logSize n p)) ∧ changed n Y s j x}

theorem flip_project (hs:3≤s) (x:Rows n p) (j:Fin p)
    (col:∀i,|x i j|≤r*√n/√(logSize n p))
    (ok:√n*(1-1/s^2) ≤ columnNorm x j)
    (sm:|shift n Y x|≤1/(2*s))
    (fl:changed n Y s j x) : s^2-2≤proj n r s j x:=by
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have mp:=sqrt_pos.mpr np
  have sp:0<s:=by linarith
  have h1:1/s^2<1:=(div_lt_one (by positivity)).mpr (by nlinarith)
  have yp:=sub_pos.mpr h1
  have cp:=(mul_pos mp yp).trans_le ok
  have col₁:s-1/s≤component x j:=by
    let X:=halves n 0 (x:Rows (n+0) p)
    have fx:=flip_column (n:=n) (f:=Y) (s:=s) (show n=n+0 by omega) X.1 X.2 j
      (le_refl _) (le_refl _) (le_refl 0)
    unfold X at fx
    rw [recover_halves] at fx
    exact (fx fl).1 hs sm
  have clean (i:Fin n):cut (r*√n/√(logSize n p)) (x i j)=x i j:=if_pos (col i)
  have eq:proj n r s j x=(s/√n)*(component x j*columnNorm x j):=by
    unfold proj component
    simp_rw [clean]
    rw [div_mul_cancel₀ _ cp.ne',mul_sum]
  have cp₁:0≤s-1/s:=sub_nonneg.mpr ((div_le_iff₀ sp).mpr (by nlinarith))
  have lo:s^2-2 ≤ (s/√n)*((s-1/s)*(√n*(1-1/s^2))):=by
    have e:(s/√n)*((s-1/s)*(√n*(1-1/s^2)))=s^2-2+1/s^2:=by field_simp <;> ring
    rw [e];exact le_add_of_nonneg_right (by positivity)
  rw [eq]
  exact lo.trans (mul_le_mul_of_nonneg_left (mul_le_mul col₁ ok (mul_nonneg mp.le yp.le)
    (cp₁.trans col₁)) (div_nonneg sp.le mp.le))

theorem shift_fail (hs:3≤s) (sc:HasScore (P:Measure (Vec p)) Y A) (an:0≤A)
    (sg:s≤L*densityScale p):
    (Base.sample P n).real {x|1/(2*s) < |shift n Y x|} ≤
      9*(2*L)^2*A*(logSize n p^3/n):=by
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have qp:0<densityScale p:=by unfold densityScale; positivity
  have sp:0<s:=by linarith
  let g:=2*s/densityScale p*√(logSize n p)
  have gp:0<g:=by unfold g;positivity
  have gc:|g|≤2*L*√(logSize n p):=by
    rw [abs_of_pos gp]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ qp).mpr (by linarith only [sg])) (sqrt_nonneg _)
  refine (measureReal_mono ?_).trans (mean_failure sc an gc)
  intro x hx
  change 1/densityScale p < |g*empirical Y x|
  have eq:g*empirical Y x=2*s/densityScale p*shift n Y x:=by unfold g empirical shift;ring
  rw [eq,abs_mul,abs_of_pos (by positivity:0<2*s/densityScale p)]
  have he:1/densityScale p=2*s/densityScale p*(1/(2*s)):=by field_simp
  rw [he]
  exact mul_lt_mul_of_pos_left hx (by positivity)

theorem den_fail (hs:3≤s) (mn:0≤M) (law:dataClass P M κ U)
    (ss:s≤L*√(logSize n p)):
    (Base.sample P n).real (small_denominator n p s) ≤
      (1+4*(1+M)*L^4)*(logSize n p^3/n) := by
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  by_cases room : 4*(1+M)*L^4*(logSize n p)^3 ≤ n
  · refine ((denominator law (by linarith : 1<s)).trans
      (union_exp mn (by linarith) ss room)).trans ?_
    apply le_mul_of_one_le_left (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  · apply measureReal_le_one.trans
    rw [←mul_div_assoc]
    apply (one_le_div np).mpr
    exact (le_of_not_ge room).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (by positivity))

#print axioms flip_project
#print axioms shift_fail
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
