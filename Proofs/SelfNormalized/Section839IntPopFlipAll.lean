import SelfNormalized.Section839IntPopFlipRate
import SelfNormalized.Section838Discount
import SelfNormalized.Section839IntPopFlipCost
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

def flipTotal (M A U η r u ρ:ℝ) :=
  let L:=Response.factor η
  let K:=|Response.lowCount U η|+fee M L r 2*|Response.densityCost U η|
  9*(2*L)^2*A+(1+4*(1+M)*L^4)+3*K*flipPrice M A L r u ρ

variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]

theorem flips_all (h:Response.Central P F M κ U η (Response.height η p) s)
    (mn:0≤M) (small:logSize (k+m) p^3/(↑(k+m):ℝ)≤1) (rp:0<r)
    (sc:HasScore (P:Measure (Vec p)) Y A) (an:0≤A)
    (bal₁:k+m≤3*k) (bal₂:k+m≤3*m) (gap:projectedGap P 1 u ρ)
    (up:0<u) (r0:0≤ρ) (r1:ρ<1):
    (Base.sample P (k+m)).real (flipEvent (k+m) Y s r) ≤
      flipTotal M A U η r u ρ * (logSize (k+m) p^3/(↑(k+m):ℝ)):=by
  let n:=k+m
  let L:=Response.factor η
  let K:=|Response.lowCount U η|+fee M L r 2*|Response.densityCost U η|
  let C:=flipPrice M A L r u ρ
  let D:=logSize n p
  let μ:=Base.sample P n
  let E:=fun j:Fin p=>{x:Rows n p|changed n Y s j x}
  have ln:0≤L:=zero_le_one.trans (Response.fac_one _)
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have dn:logSize 1 p≤D:=by
    unfold D logSize
    rw [Nat.cast_one,log_one]
    linarith only [Real.log_natCast_nonneg n]
  have sp:|s|≤L*√D:=h.sq.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt dn) ln)
  have sg:s≤L*densityScale p:= (le_abs_self s).trans (h.sq.trans
    (mul_le_mul_of_nonneg_left (Response.dim_lower p) ln))
  have cn:0≤C:=flipPrice_nn mn an ln r1
  have fe:0≤fee M L r 2:=by unfold fee; positivity
  have qp:1≤densityScale p:=by unfold densityScale;exact le_add_of_nonneg_right (sqrt_nonneg _)
  have qn:=zero_le_one.trans qp
  have one (z:ℝ) (ss:|z|≤L*√D) (j:Fin p) :
      (tilt n n P z r j).real (E j)≤C*(D^2/n):=
    (tilted_flip h.law mn rp.le sc an gap up r0 r1 bal₁ bal₂ ss s j).trans
      (flip_scalar mn an ln r1 sp)
  change μ.real (flipEvent n Y s r) ≤
    (9*(2*L)^2*A+(1+4*(1+M)*L^4)+3*K*C)*(D^3/n)
  rcases le_total 3 s with hs | hs
  · have sn:0≤s:=by linarith
    let G:=fun j:Fin p=>E j∩{x|s^2-2≤proj n r s j x}
    let H:=fee M L r 2 * exp (-(s^2)/2)
    have hn:0≤H:=by unfold H;positivity
    have hp:(p:ℝ)*H≤K*densityScale p:=by
      have eq:(p:ℝ)*H=fee M L r 2*((p:ℝ)*exp (-s^2/2)):=by unfold H;ring
      rw [eq]
      refine (mul_le_mul_of_nonneg_left h.discount fe).trans ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self _) fe).trans
        (le_add_of_nonneg_left (abs_nonneg _))) qn
    have cut(j:Fin p):μ.real (G j)≤H*(C*(D^2/n)):=by
      refine (discount (t:=s^2-2) h.law rp sn j (E j) (changed_meas sc.meas s j)).trans ?_
      exact mul_le_mul (strong_discount mn ln rp sn ((le_abs_self s).trans sp) small 2)
        (one s sp j) measureReal_nonneg hn
    have cost:=flip_union_scalar P hn cn hp cut
    let T:={x:Rows n p|1/(2*s) < |shift n Y x|}
    let V:=small_denominator n p s
    have subset:flipEvent n Y s r ⊆ (T∪V)∪⋃j,G j:=by
      rintro x ⟨j,col,fl⟩
      by_cases sm:|shift n Y x|≤1/(2*s)
      · by_cases ok:√n*(1-1/s^2)≤columnNorm x j
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j,fl,flip_project hs x j col ok sm fl⟩)
        · exact Or.inl (Or.inr ⟨j,lt_of_not_ge ok⟩)
      · exact Or.inl (Or.inl (lt_of_not_ge sm))
    apply (measureReal_mono subset).trans
    apply (measureReal_union_le _ _).trans
    rw [add_mul,add_mul]
    exact add_le_add ((measureReal_union_le T V).trans (add_le_add (shift_fail hs sc an sg)
      (den_fail hs mn h.law ((le_abs_self s).trans sp)))) cost
  · have low:(p:ℝ)*1≤K*densityScale p:=by
      rw [mul_one]
      have ke:(p:ℝ)≤K:= (h.low_count hs).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (mul_nonneg fe (abs_nonneg _))))
      exact ke.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans ke) qp)
    have cut(j:Fin p):μ.real (E j)≤1*(C*(D^2/n)):=by
      have eq:tilt n n P 0 r j = μ:=by
        unfold tilt
        simp only [zero_div,zero_mul,sum_const_zero]
        exact tilted_const (Base.sample P n) 0
      rw [one_mul,←eq]
      exact one 0 (by rw [abs_zero];positivity) j
    have sub:flipEvent n Y s r⊆⋃j,E j:=by
      rintro x ⟨j,_,fl⟩
      exact Set.mem_iUnion.mpr ⟨j,fl⟩
    apply ((measureReal_mono sub).trans (flip_union_scalar P zero_le_one cn low cut)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

#print axioms flips_all
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
