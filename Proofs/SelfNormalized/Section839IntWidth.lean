import SelfNormalized.Section838StripNorm
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base EvenFit.Motion EvenFit.Moving
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

theorem weight_ge (an:0≤A) (ru:ρ<1):3≤weight A ρ u:=by
  have c:0<cushion ρ:=by unfold cushion;linarith
  exact le_trans (le_add_of_nonneg_right (show 0≤(1+A)/cushion ρ by positivity))
    (le_add_of_nonneg_right (sq_nonneg _))

theorem interval_band [NeZero n] [NeZero p] (an:0≤A) (ru:ρ<1) (up:0<u)
    (fine:mesh n p A ρ u≤1):
    let e:=√(logSize n p)/√n
    let R:=cushion ρ/(e*(1+A))
    2*u≤R ∧ 1/(mesh n p A ρ u*√n)≤R:=by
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

  have ka:1+A≤K*cushion ρ:=(div_le_iff₀ c).mp
    (le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤3)) (le_add_of_nonneg_right (sq_nonneg _)))
  have hd:√D*(1+A) ≤ D^2*(K*cushion ρ):=mul_le_mul (sj.trans sq) ka (by positivity) (by positivity)
  change 1/((K*D^2/n)*√n) ≤ (cushion ρ/(√D/√n*(1+A)))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [show √D/√n*(1+A)=√D*(1+A)/√n by ring,div_le_iff₀ (by positivity)]
  exact hd.trans_eq (by rw [mul_assoc (cushion ρ),mul_assoc _ (√n),←pow_two,sq_sqrt np.le] <;> field_simp <;> ring)

end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
