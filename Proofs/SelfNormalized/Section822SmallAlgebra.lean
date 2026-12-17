import SelfNormalized.Section822Budget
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
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}

theorem small_price (k:ℕ) (ln:0≤L) (mn:0≤M) :
    Motion.price k L M ≤ (L+2+2*M)*((k:ℝ)+1)^2 := by
  have i:1≤((k:ℝ)+1)^2:=one_le_pow₀ (by simp)
  have j:(k:ℝ)^2≤((k:ℝ)+1)^2:=by gcongr; simp
  unfold Motion.price
  nlinarith only [mul_le_mul_of_nonneg_left i (show 0≤L+2 by linarith),
    mul_le_mul_of_nonneg_left j mn]

theorem small_cost (k:ℕ) :
    cost ((k:ℝ)/32) ≤ cost 0 * exp (((k:ℝ)+1)/16) := by
  have i:1≤exp (((k:ℝ)+1)/16):=Real.one_le_exp (by positivity)
  have j:exp ((k:ℝ)/32) ≤ exp (((k:ℝ)+1)/16):=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  unfold cost tangentTaylorConstant
  rw [Real.exp_zero]
  have g:=le_mul_of_one_le_right
    (show 0≤exp 1+4+(4+exp 1)*exp 1+5 by positivity) i
  linarith only [g,j]

/-- A single scaled cubic control pays both prices, for every n. -/
theorem small_both [NeZero n] {v z R Q:ℝ}
    (vn:0≤v) (bn:0≤B) (rn:0≤R) (v1:v≤1)
    (vz:v≤z) (v3:v^3≤z/n) (bz:B≤z/n)
    (cq:cost c≤Q) (small:260*Q*z*R≤(1-ρ)/8) (nn:0≤ρ) :
    (fee c v B 4*R+fee c v B 3*R)≤1/n ∧ variation c v B*R ≤ (1-ρ)/8 := by
  have zn:=vn.trans vz
  have n1:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have np:0<(n:ℝ):=by positivity
  have v4:v^4≤z/n:=by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) v1).trans v3
  have qn:= (cost_nn _).trans cq
  have bd:∀i:ℕ, v^i≤z/n → fee c v B i*R ≤ Q*(64*(z/n)+z/n)*R:=by
    intro i vi
    unfold fee
    gcongr
  constructor
  · calc
      _ ≤ Q*(64*(z/n)+z/n)*R+Q*(64*(z/n)+z/n)*R:=add_le_add (bd 4 v4) (bd 3 v3)
      _ = (130*Q*z*R)/n := by ring
      _ ≤ 1/n := by
        apply div_le_div_of_nonneg_right _ np.le
        linarith only [small,nn]
  · have qt:1+exp c≤Q:=by linarith only [(cost_big c).2.2.1,cq]
    have q1:1≤Q:=by linarith only [(cost_big c).1,cq]
    have bm:B≤Q*z:=bz.trans ((div_le_self zn n1).trans (le_mul_of_one_le_left zn q1))
    unfold variation
    calc
      _ ≤ (2*Q*z*64+Q*z)*R := by gcongr
      _ = 129*Q*z*R := by ring
      _ ≤ 260*Q*z*R := by gcongr; norm_num
      _ ≤ _ := small
end OrdinaryWildThreeHalves.EvenFit.Signed
