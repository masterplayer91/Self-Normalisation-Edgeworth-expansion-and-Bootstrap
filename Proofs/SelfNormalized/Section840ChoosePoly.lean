import SelfNormalized.Section840ChooseConstants
import SelfNormalized.Section840ChooseMotion
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
section
variable [NeZero n] [NeZero p]
def multiplier (k:ℕ) (K E c L M a κ U:ℝ) :=
  exp 1 * (exp 1*leading c (2*K) E (Motion.price k L M)) *
    (fitIntegral k a + 2*25^6) * geom κ U^k

theorem multiplier_bound (kn:0≤K) (en:0≤E) (ln:0≤L) (mn:0≤M)
    (ap:0<a) (up:0<U) (c:ℝ)
    (tiltCap:(jitterV n p k L ρ:ℝ)*contourSize k κ Y ≤ 2) :
    priceOrtho n p k K E c L M a κ U Y ρ ≤ multiplier k K E c L M a κ U*(rate n p)^2 := by
  have q:=costK_nn n p k kn en c ln mn
  have y:0≤ integralK n p k K E c L M a:=by
    unfold integralK fitIntegral fitAbsorb fitRate;positivity
  have g:0≤geom κ U^k:=by unfold geom;positivity
  have t:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (show (jitterV n p k L ρ:ℝ)*contourSize k κ Y/2 ≤1 by linarith)) y) g
  refine t.trans_eq ?_
  unfold multiplier integralK costK
  ring

end
def blockConstant (k:ℕ) (K E c L M a κ U W ρ:ℝ) :=
    3*multiplier k K E c L M a κ U + motionFee k κ U W L ρ

/-- An exponential envelope, uniform over every nonempty block. -/
def BlockGrowth (f:ℕ→ℝ) : Prop :=
  ∃ C:ℝ, 0≤C ∧ ∀ k:ℕ, 1≤k → |f k|≤C^k

namespace BlockGrowth
variable {f g:ℕ→ℝ}

theorem const (x:ℝ): BlockGrowth (fun _=>x):=by
  refine ⟨1+|x|,by positivity,fun k hk=>?_⟩
  have h:=pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x) : 1≤1+|x|) hk
  rw [pow_one] at h
  exact (le_add_of_nonneg_left zero_le_one).trans h

theorem index : BlockGrowth (fun k=>(k:ℝ)):=by
  refine ⟨exp 1,(exp_pos _).le,fun k _=>?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _),←exp_nat_mul,mul_one]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem geometric (x:ℝ): BlockGrowth (fun k=>x^k):=by
  exact ⟨|x|,abs_nonneg x,fun k _=>(abs_pow _ _).le⟩

theorem exp32:BlockGrowth (fun k=>exp ((k:ℝ)/32)):=by
  refine ⟨exp (1/32),(exp_pos _).le,fun k _=>?_⟩
  rw [abs_of_pos (exp_pos _),←exp_nat_mul,mul_one_div]

theorem mul (hf:BlockGrowth f) (hg:BlockGrowth g):BlockGrowth (fun k=>f k*g k):=by
  obtain ⟨x,hx,u⟩:=hf
  obtain ⟨y,hy,v⟩:=hg
  refine ⟨x*y,mul_nonneg hx hy,fun k hk=>?_⟩
  rw [mul_pow,abs_mul]
  exact mul_le_mul (u k hk) (v k hk) (abs_nonneg _) (pow_nonneg hx _)

theorem div (hf:BlockGrowth f) (x:ℝ):BlockGrowth (fun k=>f k/x):=by
  simpa only [div_eq_mul_inv] using hf.mul (const x⁻¹)

theorem add (hf:BlockGrowth f) (hg:BlockGrowth g):BlockGrowth (fun k=>f k+g k):=by
  obtain ⟨x,hx,u⟩:=hf
  obtain ⟨y,hy,v⟩:=hg
  refine ⟨2*(x+y),by positivity,fun k hk=>?_⟩
  rw [mul_pow]
  have p:=pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hk
  rw [pow_one] at p
  have m:= (u k hk).trans (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) k)
  have r:= (v k hk).trans (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) k)
  exact (abs_add_le _ _).trans ((add_le_add m r).trans ((two_mul _).ge.trans
    (mul_le_mul_of_nonneg_right p (by positivity))))

theorem pow (hf:BlockGrowth f) (m:ℕ):BlockGrowth (fun k=>f k^m):=by
  obtain ⟨x,hx,u⟩:=hf
  refine ⟨x^m,pow_nonneg hx _,fun k hk=>?_⟩
  rw [abs_pow,←pow_mul,Nat.mul_comm m k,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (u k hk) _

theorem sqrt (hf:BlockGrowth f):BlockGrowth (fun k=>√(f k)):=by
  obtain ⟨x,hx,u⟩:=hf
  refine ⟨1+x,by positivity,fun k hk=>?_⟩
  rw [abs_of_nonneg (sqrt_nonneg _)]
  have h1:1≤(1+x)^k:=one_le_pow₀ (le_add_of_nonneg_right hx)
  have z: f k≤(1+x)^k := (le_abs_self _).trans
    ((u k hk).trans (pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one) _))
  have z2:f k≤((1+x)^k)^2:=by
    rw [sq]
    exact z.trans (le_mul_of_one_le_right (zero_le_one.trans h1) h1)
  exact (sqrt_le_sqrt z2).trans_eq (sqrt_sq (zero_le_one.trans h1))

theorem rpow_half (x:ℝ) (xn:0≤x):BlockGrowth (fun k=>x^((k:ℝ)/2)):=by
  have h:(fun k:ℕ=>x^((k:ℝ)/2))=(fun k:ℕ=>(x^(1/2:ℝ))^k):=by
    funext k
    rw [←Real.rpow_natCast,←Real.rpow_mul xn,one_div_mul_eq_div]
  rw [h]
  exact geometric _

end BlockGrowth
namespace BlockGrowth

theorem width_growth (L ρ:ℝ): BlockGrowth (fun k=>width k L ρ):=by
  unfold width
  exact (((((const 208).mul (index.pow 2)).mul (const ((1+L)^2))).mul
    (index.add (const 1))).div (cushion (slack ρ)^2)).sqrt

theorem motion_growth (κ U W L ρ:ℝ):BlockGrowth (fun k=>motionFee k κ U W L ρ):=by
  unfold motionFee
  exact ((((const 4).mul index).mul (const
    (2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ))).mul (width_growth L ρ)).mul (const (1+W))

theorem integral_growth {a:ℝ} (ap:0<a):BlockGrowth (fun k=>fitIntegral k a):=by
  unfold fitIntegral
  exact (const (fitAbsorb a)).mul (rpow_half (π/fitRate a) (by unfold fitRate;positivity))

theorem cost_growth:BlockGrowth (fun k=>cost ((k:ℝ)/32)):=by
  unfold cost tangentTaylorConstant
  exact ((const (exp 1+4)).add exp32).add
    (((const ((4+exp 1)*exp 1)).add exp32).add (const 5))

theorem price_growth (L M:ℝ):BlockGrowth (fun k=>Motion.price k L M):=by
  unfold Motion.price
  exact (const L).add ((const 2).add ((const 2).mul (index.mul (index.mul (const M)))))

theorem fare_growth (A E L M:ℝ) (i:ℕ):BlockGrowth (fun k=>
    fare ((k:ℝ)/32) (2*((k:ℝ)*A)) E (Motion.price k L M) i):=by
  unfold fare
  have h:=(const 2).mul ((const 2).mul (index.mul (const A)))
  exact (cost_growth.mul (((const 64).mul (h.pow i)).add (const E))).mul (price_growth L M)

theorem leading_growth (A E L M:ℝ):BlockGrowth (fun k=>
    leading ((k:ℝ)/32) (2*((k:ℝ)*A)) E (Motion.price k L M)):=by
  unfold leading
  have h:=(const 2).mul (index.mul (const A))
  exact ((const (exp 1)).mul ((fare_growth A E L M 4).add ((const 16).mul (h.pow 4)))).add
    (((const (exp 1)).mul (fare_growth A E L M 3)).pow 2)

theorem multiplier_growth (A E L M a κ U:ℝ) (ap:0<a):BlockGrowth (fun k=>
    multiplier k ((k:ℝ)*A) E ((k:ℝ)/32) L M a κ U):=by
  unfold multiplier
  exact (((const (exp 1)).mul ((const (exp 1)).mul (leading_growth A E L M))).mul
    ((integral_growth ap).add (const (2*25^6)))).mul (geometric (geom κ U))

end BlockGrowth

/-- The strict-orthant coefficient is uniformly bounded by a geometric
sequence in the number of coordinates in the intersection. -/
theorem blockConstant_geometric (A E L M a κ U W ρ:ℝ) (ap:0<a):
    ∃ z:ℝ, 0≤z ∧ ∀ k:ℕ, 1≤k →
      blockConstant k ((k:ℝ)*A) E ((k:ℝ)/32) L M a κ U W ρ ≤ z^k:=by
  obtain ⟨z,zn,h⟩:=((BlockGrowth.const 3).mul
    (BlockGrowth.multiplier_growth A E L M a κ U ap)).add (BlockGrowth.motion_growth κ U W L ρ)
  exact ⟨z,zn,fun k hk=>(le_abs_self _).trans (h k hk)⟩

#print axioms blockConstant_geometric

end OrdinaryWildThreeHalves.EvenFit.Signed
