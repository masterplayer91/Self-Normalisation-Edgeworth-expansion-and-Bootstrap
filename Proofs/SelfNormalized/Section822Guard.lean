import SelfNormalized.Section822Tail
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {T s w:ℝ}

def unsafeRow (n:ℕ) (h:Vec p→ℝ) (T:ℝ):Set (Rows n p) := {x | ∃i,x i∉safe h T}

theorem lost (sc:Score P h L) (tp:0<T) (n:ℕ) :
    (sample P n).real (unsafeRow n h T) ≤ (n:ℝ)*L/T^2 := by
  have sm:=safe_meas sc.meas T
  have a:(P:Measure (Vec p)).real (safe h T)ᶜ ≤ L/T^2 := by
    have d:=integral_mono ((integrable_const (T^2)).indicator sm.compl) sc.second.int
      (show ((safe h T)ᶜ.indicator fun _=>T^2) ≤ (fun x=>h x^2) from by
        intro x
        dsimp only
        by_cases bad:x∈(safe h T)ᶜ
        · rw [Set.indicator_of_mem bad,←sq_abs (h x)]
          exact pow_le_pow_left₀ tp.le (le_of_not_ge (show ¬|h x|≤T from bad)) _
        · rw [Set.indicator_of_not_mem bad];exact sq_nonneg _)
    rw [integral_indicator_const _ sm.compl,smul_eq_mul] at d
    exact (le_div_iff₀ (by positivity)).mpr (d.trans sc.second.est)
  unfold unsafeRow
  rw [Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le ..).trans ?_
  rw [mul_div_assoc]
  have e(i:Fin n):(sample P n).real {x:Rows n p|x i∉safe h T}≤L/T^2:=by
    have q:=map_measureReal_apply (sample_row_preserving P i).measurable sm.compl
      (μ:=sample P n)
    rw [(sample_row_preserving P i).map_eq] at q
    exact q.symm.le.trans a
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) fun i _=>e i

def ceiling (n p:ℕ) (c:ℝ) := c*n/(logSize n p*√(logSize n p))

theorem lost_rate [NeZero n] [NeZero p] (sc:Score P h L) {c:ℝ} (cp:0<c) :
    (sample P n).real (unsafeRow n h (ceiling n p c)) ≤ (L/c^2)*(rate n p)^2 := by
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have tp:0<ceiling n p c:=by unfold ceiling;positivity
  refine (lost sc tp n).trans_eq ?_
  rw [rate_squared,ceiling,div_pow,mul_pow (logSize n p),sq_sqrt dp.le]
  field_simp;ring

theorem common_rate [NeZero n] [NeZero p] (sc:Score P h L) (k:ℕ)
    {c W:ℝ} (cn:0≤c) (wn:0≤W) (sz:4≤W*s)
    (price:(k+1)*exp (W*(k+1)*c)*W^2*(rate n p)^2*L≤logSize n p) :
    (sample P n).real (exceptional n h (ceiling n p c) s) ≤
      exp (-(((k:ℝ)+1)*logSize n p)) := by
  let D:=logSize n p
  let w:=W*(k+1)*D
  let T:=ceiling n p c
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have t:0≤T:=by unfold T ceiling;unfold D at dp;positivity
  refine (common_tail sc t s n (show 0≤w by unfold w;positivity)).trans (exp_le_exp.mpr ?_)
  let u:=w*√D/n
  have eq:u*T=W*(k+1)*c:=by change w*√D/n*(c*n/(D*√D))=_;unfold w;field_simp;ring
  have sq:(n:ℝ)*u^2=(W*(k+1))^2*(rate n p)^2:=by
    unfold u w
    rw [div_pow,mul_pow _ (√D),sq_sqrt dp.le,rate_squared]
    change _= _*(D^3/n);field_simp;ring
  change (n:ℝ)*(exp (u*T)*u^2*L)-w*(s/2) ≤ -(((k:ℝ)+1)*D)
  rw [eq,show (n:ℝ)*(exp (W*(k+1)*c)*u^2*L)=exp (W*(k+1)*c)*(n*u^2)*L by ring,sq]
  change _≤D at price
  unfold w
  linarith only [mul_le_mul_of_nonneg_left price (show 0≤(k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right sz (show 0≤((k:ℝ)+1)*D by positivity)]

end OrdinaryWildThreeHalves.EvenFit.Signed
