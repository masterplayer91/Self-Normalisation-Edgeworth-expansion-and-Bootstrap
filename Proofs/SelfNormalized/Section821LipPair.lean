import SelfNormalized.Section821Pair
import SelfNormalized.Section821LipFreeze
import SelfNormalized.Section821LipTaylor
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

open SelfNormalized.WildCube (Parameters Data fitted wildCDF signedError)
open SelfNormalized.Experiments (maximum uniformError wildSingle)
open SelfNormalized.Specification (projectedGap)
open Moving (edge dim_eq)
variable {ν:ProbabilityMeasure ℝ} {β u γ a c Q G C K W N d:ℝ}
  {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ} {H T:Table p}
set_option maxHeartbeats 4400000

theorem bill_cost [NeZero p] [NeZero k] [NeZero n] (bal:n≤3*k)
    (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (sc:curve A s∈Icc η (1-η)) (mn:0≤M)
    (mass:priceMass H ≤ C*(√(logSize 1 p))^3) (wn:0≤W):
    let S:=gaussianSaddleCap (η/2)
    let K:=varC M S S*C^2
    Moving.Costs n P s (fun x:Rows k p=>W*freezeBill P H x) (W*(K*rate n p^2)):=by
  intro S K
  obtain ⟨u,v⟩:=freeze_half bal data fac ep eu sc mn mass
  refine ⟨?_,fun i=>(v i).mul wn⟩
  have z: (logSize 1 p)^2/n ≤ rate n p^2:=by
    rw [rate_squared]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have ll:=logSize_ge_one 1 p
    exact (pow_le_pow_left₀ (zero_le_one.trans ll) (log_restrict p) 2).trans
      (pow_le_pow_right₀ (logSize_ge_one n p) (by decide))
  have kn:0≤K:=by unfold K varC;positivity
  have q:=u.mul wn
  exact ⟨q.meas,q.nn,q.int,q.est.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left z kn) wn)⟩

theorem bill_split {l:ℕ} [NeZero k] [NeZero l] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (H:Table p) (x:Rows (k+l) p):
    freezeBill P H x≤2*freezeBill P H (halves k l x).1+2*freezeBill P H (halves k l x).2:=by
  have z:=pow_le_pow_left₀ (gram_abs_nn P H x) (split_gram_abs P H x) 2
  have y:=sq_nonneg (gramAbs P H (halves k l x).1-gramAbs P H (halves k l x).2)
  have u:=one_div_nonneg.mpr (zero_le_one.trans (logSize_ge_one 1 p))
  unfold freezeBill
  linarith only [mul_le_mul_of_nonneg_left z u,mul_nonneg u y]

theorem edge_charge (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (gn:0≤G) (wn:0≤W) (C:ℝ):
    ∃L:ℝ,0<L ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s a:ℝ},curve A s∈Icc η (1-η) →
    ∀H T:Table p, a^2*gramMass H^2≤G*logSize 1 p →
    priceMass T ≤ C*(√(logSize 1 p))^3 →
    (sample P n).real {x|edge P H a s x≤W*freezeBill P T x} ≤ L*(logSize n p^3/n):=by
  obtain ⟨D,dp,pair⟩:=Moving.pair up r0 r1 mn kp ep eu gn
  let S:=gaussianSaddleCap (η/2)
  let K:=varC M S S*C^2
  have kn:0≤K:=by unfold K varC;positivity
  let L:=D*(2*W*K+1)
  have lp:0<L:=by unfold L;positivity
  refine ⟨L+1,by positivity,?_⟩
  intro n p _ _ P κ A data gap fac s a sc H T mass wt
  by_cases e:n=1
  · refine measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      (by linarith only [lp]) ?_)
    rw [e,Nat.cast_one,div_one]
    exact one_le_pow₀ (logSize_ge_one _ _)
  have np:=NeZero.pos n
  let i:=n/2
  let j:=n-i
  have split:i+j=n:=by unfold j i;omega
  haveI:NeZero i:=⟨by unfold i;omega⟩
  haveI:NeZero j:=⟨by unfold j i;omega⟩
  haveI:NeZero (i+j):=⟨by omega⟩
  have bi:i+j≤3*i:=by unfold j i;omega
  have bj:i+j≤3*j:=by unfold j i;omega
  let d:=2*W*(K*rate (i+j) p^2)
  have dn:0≤d:=by unfold d;positivity
  let w:=fun {m:ℕ} (x:Rows m p)=>2*W*freezeBill P T x
  have cost {m:ℕ} [NeZero m] (bm:i+j≤3*m):Moving.Pair (i+j) P s (w (m:=m)) d:=by
    refine ⟨bill_cost bm data fac ep eu sc mn wt (by positivity),?_⟩
    have f:=bill_cost bm (rotated (negs p) P data)
      (fun i j=>(fac i j).trans (neg_corr P i j).symm) ep eu sc mn wt (by positivity:0≤2*W)
    have eq(x:Rows m p):freezeBill P T (rows (negs p) x)=freezeBill (law (negs p) P) T x:=by
      rw [←freeze_neg P T (rows (negs p) x)]
      have inv:rows (negs p) (rows (negs p) x)=x:=by funext i j;simp [rows,reflect,negs,pm]
      rw [inv]
    simp only [w,eq];exact f
  have b:=pair bi bj P A data gap fac sc dn H mass _ _ (cost bi) (cost bj)
  have a₁:(sample P (i+j)).real {x|edge P H a s x≤W*freezeBill P T x} ≤
      L*(logSize (i+j) p^3/(i+j:ℕ)):=by
    refine (measureReal_mono ?_).trans (b.trans_eq ?_)
    · intro x hx
      change edge P H a s x≤_ at hx
      apply hx.trans
      refine (mul_le_mul_of_nonneg_left (bill_split P T x) wn).trans_eq ?_
      unfold w;ring
    · rw [←rate_squared]
      unfold d L;ring
  have r:0≤logSize n p^3/n:=by rw [←rate_squared];positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (show L≤L+1 by linarith) r)
  let claim (m:ℕ) : Prop := (sample P m).real {x|edge P H a s x≤W*freezeBill P T x} ≤ L*(logSize m p^3/m)
  change claim n
  change claim (i+j) at a₁
  simpa only [split] using a₁

end OrdinaryWildThreeHalves.EvenFit
