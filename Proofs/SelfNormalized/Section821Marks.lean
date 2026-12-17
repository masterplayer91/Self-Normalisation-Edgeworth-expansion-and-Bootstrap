import SelfNormalized.Section821Gram
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

theorem marks_half [NeZero p] [NeZero h] [NeZero n] (bal:n≤3*h) (sm:h≤n)
    (data:dataClass P M κ U)
    (fac:∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (central:curve F s∈Icc η (1-η)) (mn:0≤M)
    (size:a^2*gramMass H^2≤G*logSize 1 p):
    let D:=logSize n p
    let b:=varC M (gaussianSaddleCap (η/2)) (gaussianSaddleCap (η/2))*G*((logSize 1 p)^2/n)
    Charge (sample P h) (fun x=>shift n (marks n H P a) x ^ 2) b ∧
    ∀j:Fin p,Charge (tiltedRows P h (s/√n) (1*√n/√D) j) (fun x=>shift n (marks n H P a) x ^ 2) b:=by
  intro D b
  have hp:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one _ _)
  let S:=gaussianSaddleCap (η/2)
  have sn:0≤S:=sqrt_nonneg _
  constructor
  · have q:=marks_tilt bal sm data mn size (hi:=0) (v:=0) (S:=S)
      le_rfl (by simpa using sn) (by rw [abs_zero];positivity) (0:Fin p)
    simpa [tiltedRows] using q
  intro j
  have r:=Move.central_abs F ep central
  have l:|s|≤S*√(logSize 1 p):=gaussian_central_absolute P F data fac (by positivity:0<η/2)
    (by linarith:η/2<1) r
  have c1:|s/√n|≤S*√(logSize 1 p)/√n:=by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr hp)]
    exact div_le_div_of_nonneg_right l (by positivity)
  have c2:|s/√n| *(1*√n/√D)≤S:=by
    have ld:logSize 1 p≤D:=by
      simp only [D,logSize,Nat.cast_one,log_one,add_zero]
      linarith only [log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)]
    have c3:=c1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ld) sn) (sqrt_nonneg _))
    apply (mul_le_mul_of_nonneg_right c3 (by positivity:0≤1*√n/√D)).trans_eq
    field_simp
  exact marks_tilt bal sm data mn size (by positivity) c2 c1 j


theorem dim_eq (p:ℕ): rootDim p=√(logSize 1 p):=by simp [rootDim,logSize]

def pad (n:ℕ) (Y γ u s:ℝ) (f:Vec p→ℝ) (w:Rows m p→ℝ) (x:Rows m p):=
  1/rootDim p*w x + (1+|s|)*(shift n f x)^2 + mesh n p Y γ u

theorem safe [NeZero p] [NeZero n] {Y:ℝ}
    (yn:0≤Y) (gu:γ<1) {w:Rows m p→ℝ} (wn:∀x,0≤w x):
    Guard n Y γ u s f (pad n Y γ u s f w):=by
  have hp:=root_pos p
  have d:=zero_lt_one.trans_le (logSize_ge_one n p)
  have e:=weight_ge (u:=u) yn gu
  have z:0≤weight Y γ u:=by linarith
  have mp:0≤mesh n p Y γ u:=by unfold mesh;positivity
  intro x
  unfold pad
  have q:=mul_nonneg (one_div_pos.mpr hp).le (wn x)
  exact ⟨(le_add_of_nonneg_left q).trans (le_add_of_nonneg_right mp),
    le_add_of_nonneg_left (add_nonneg q (by positivity))⟩

def overhead (n p:ℕ) (s Y γ u K:ℝ) :=
    (1+|s|)*(K*((logSize 1 p)^2/n))+mesh n p Y γ u

theorem overhead_bound [NeZero n] [NeZero p] {S K Y:ℝ}
    (sn:0≤S) (kn:0≤K) (yn:0≤Y) (gu:γ<1) (ss:|s|≤S*√(logSize 1 p)):
    rootDim p*overhead n p s Y γ u K≤
      ((1+S)*K+weight Y γ u)*rate n p^2:=by
  let D:=logSize n p
  let l:=logSize 1 p
  have dl:l≤D:=log_restrict p
  have l1:1≤l:=logSize_ge_one ..
  have lp:=zero_lt_one.trans_le l1
  have d1:=l1.trans dl
  have dp:=zero_lt_one.trans_le d1
  have w:=weight_ge (u:=u) yn gu
  have wn:0≤weight Y γ u:=by linarith
  have sl:√l≤l:=(sqrt_le_iff).mpr ⟨lp.le,by nlinarith⟩
  have ls:√l*(1+|s|)≤(1+S)*D:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left dl (by positivity:0≤1+S))
    have r:=mul_le_mul_of_nonneg_left ss (sqrt_nonneg l)
    change √l*|s|≤√l*(S*√l) at r
    linarith only [sl,r,congrArg (fun z=>S*z) (mul_self_sqrt lp.le)]
  rw [dim_eq,overhead,mesh,rate_squared,mul_add,add_mul ((1+S)*K)]
  apply add_le_add
  · rw [←mul_assoc]
    refine (mul_le_mul ls (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ lp.le dl 2) (Nat.cast_nonneg n)) kn) (by positivity) (by positivity)).trans_eq ?_
    unfold D;ring
  · refine (mul_le_mul_of_nonneg_right (sl.trans dl) (by positivity:0≤weight Y γ u*D^2/n)).trans_eq ?_
    unfold D;ring

end OrdinaryWildThreeHalves.EvenFit.Moving
