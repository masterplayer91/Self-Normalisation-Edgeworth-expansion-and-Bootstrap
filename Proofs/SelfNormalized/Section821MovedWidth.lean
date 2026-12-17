import SelfNormalized.Section821MovedBand
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def weight (A ρ u:ℝ):=3+(1+A)/cushion ρ + (2*u*(1+A)/cushion ρ)^2

def mesh (n p:ℕ) (A ρ u:ℝ):=weight A ρ u*logSize n p^2/n

theorem weight_ge (an:0≤A) (ru:ρ<1):3≤weight A ρ u:=by
  have c:0<cushion ρ:=by unfold cushion;linarith
  exact le_trans (le_add_of_nonneg_right (show 0≤(1+A)/cushion ρ by positivity))
    (le_add_of_nonneg_right (sq_nonneg _))

theorem band [NeZero n] [NeZero p] (an:0≤A) (ru:ρ<1) (up:0<u)
    (bal:n≤3*m) (sm:m≤n) (fine:mesh n p A ρ u≤1):
    let e:=√(logSize n p)/√n
    let R:=cushion ρ/(e*(1+A))
    2*u≤R ∧ SelfNormalized.ShortBand.Adequate m R (mesh n p A ρ u):=by
  intro e R
  let D:=logSize n p
  let K:=weight A ρ u
  have c:0<cushion ρ:=by unfold cushion;linarith
  have dn:1≤D:=logSize_ge_one ..
  have dp:=zero_lt_one.trans_le dn
  have kn:3≤K:=weight_ge an ru
  have kp:0<K:=by linarith
  have sq:D≤D^2:=by nlinarith
  have sj:√D≤D:=(sqrt_le_iff).mpr ⟨dp.le,sq⟩
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have mp:0<(m:ℝ):=by exact_mod_cast (by have:=NeZero.pos n;omega:0<m)
  have cb:(n:ℝ)≤3*(m:ℝ):=by exact_mod_cast bal
  have lo:√n≤2*√m:=by apply le_of_sq_le_sq _ (by positivity);rw [mul_pow,sq_sqrt np.le,sq_sqrt mp.le];linarith
  have ep:0<e:=div_pos (sqrt_pos.mpr dp) (sqrt_pos.mpr np)
  change K*D^2/n≤1 at fine
  constructor
  · apply (le_div_iff₀ (by positivity:0<e*(1+A))).mpr
    change 2*u*(√D/√n*(1+A))≤_
    rw [show 2*u*(√D/√n*(1+A))=2*u*(1+A)*√D/√n by ring,div_le_iff₀ (by positivity),
      ←div_le_iff₀' c,mul_div_right_comm]
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt dp.le,sq_sqrt np.le]
    have pk:(2*u*(1+A)/cushion ρ)^2≤K:=le_add_of_nonneg_left (by positivity)
    exact (mul_le_mul pk sq dp.le kp.le).trans ((div_le_one np).mp fine)
  constructor
  · change (m:ℝ)⁻¹≤K*D^2/n
    rw [←one_div,div_le_div_iff₀ mp np,one_mul]
    exact cb.trans (mul_le_mul_of_nonneg_right (kn.trans
      (le_mul_of_one_le_right kp.le (dn.trans sq))) mp.le)
  have lm:log (m:ℝ)≤D:=(log_le_log mp (by exact_mod_cast sm : (m:ℝ)≤n)).trans
    (by have lp:0≤log (p:ℝ):=log_nonneg (by exact_mod_cast NeZero.pos p);unfold D logSize;linarith)
  have ka:1+A≤K*cushion ρ:=(div_le_iff₀ c).mp
    (le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤3)) (le_add_of_nonneg_right (sq_nonneg _)))
  have hd:D*(√D*(1+A)) ≤ D^2*(K*cushion ρ):=by
    rw [←mul_assoc,pow_two];gcongr
  have h₁:=mul_le_mul hd (lo.trans (show 2*√m≤4*√m by linarith [sqrt_nonneg (m:ℝ)]))
    (sqrt_nonneg _) (by positivity)
  refine lm.trans ?_
  change D ≤ 4*((K*D^2/n)*((cushion ρ/(√D/√n*(1+A)))*√m))
  refine (le_div_iff₀ (show 0<√D*(1+A)*√n by positivity)).mpr
    (show D*(√D*(1+A)*√n) ≤ D^2*(K*cushion ρ)*(4*√m) by rw [←mul_assoc];exact h₁) |>.trans_eq ?_
  field_simp
  <;> ring_nf
  <;> rw [sq_sqrt np.le]
  <;> ring

end OrdinaryWildThreeHalves.EvenFit.Moving
