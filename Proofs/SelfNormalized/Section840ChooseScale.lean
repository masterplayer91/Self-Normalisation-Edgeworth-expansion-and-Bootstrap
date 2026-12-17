import SelfNormalized.Section840ChooseRate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
/-- Polynomial costs in the Bonferroni order can be combined with a small
exponential price without reducing the available order of truncation. -/
theorem order_small {C:ℝ} (cp:0<C) (l:ℕ) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (n p k:ℕ) [NeZero n] [NeZero p],
    1≤k → k≤truncOrder (rate n p) → rate n p ≤ δ →
    C*((k:ℝ)+1)^l*exp (((k:ℝ)+1)/16)*rate n p ≤1 := by
  let F:=16*((l:ℝ)+1)
  have fp:0<F:=by unfold F; positivity
  let G:=C*F^l
  have gp:0<G:=by unfold G; positivity
  refine ⟨min 1 (exp (-2*(1+log G))),by positivity,?_⟩
  intro n p k _ _ _ ku sr
  have rp:=positive_rate n p
  have ru:rate n p≤1:=sr.trans (min_le_left _ _)
  have lk:=Real.log_le_log rp (sr.trans (min_le_right _ _))
  rw [Real.log_exp] at lk
  let x:ℝ:=k+1
  have xp:0<x:=by unfold x; positivity
  have xu:x ≤ 6-4*log (rate n p):=by
    have kc:(k:ℝ)≤(truncOrder (rate n p):ℝ):=by exact_mod_cast ku
    unfold truncOrder at kc
    rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp] at kc
    have ce:=Nat.ceil_lt_add_one (show 0≤4*(1-log (rate n p)) by
      linarith [Real.log_nonpos rp.le ru])
    unfold x; linarith
  have xf:x ≤ F*exp (x/F):=by
    rw [mul_comm,←div_le_iff₀ fp]; linarith [Real.add_one_le_exp (x/F)]
  have pf:=pow_le_pow_left₀ xp.le xf l
  rw [mul_pow,←Real.exp_nat_mul] at pf
  have es:(l:ℝ)*(x/F)≤x/16:=by
    rw [←mul_div_assoc,div_le_div_iff₀ fp (by norm_num)]
    unfold F; nlinarith
  calc
    _ ≤ C*(F^l*exp (x/16))*exp (x/16)*rate n p := by
      have p1:=pf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr es)
        (pow_nonneg fp.le l))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left p1 cp.le) (exp_pos _).le) rp.le
    _ = G*exp (x/8)*rate n p := by
      rw [show x/8=x/16+x/16 by ring,Real.exp_add]; unfold G; ring
    _ ≤ 1 := by
      rw [←Real.exp_log gp,←Real.exp_log rp,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
      linear_combination xu / 8 + lk / 2
/-- The cubic power of the scaled frequency gives one additional
factor of n in the denominator, without any extra logarithmic cost. -/
theorem small_scale [NeZero n] [NeZero p] (k:ℕ) (a1:1≤A) (e1:1≤E)
    (ru:rate n p≤1) :
    let z:=((2*A)^3+E)*((k:ℝ)+1)^3*rate n p
    let v:=2*((k:ℝ)*A*√(logSize n p))/√n
    v ≤ z ∧ v^3 ≤ z/n ∧ E*rate n p^2/n ≤ z/n := by
  have an:0≤A:=by linarith
  have en:0≤E:=by linarith
  have rp:=positive_rate n p
  have d1:=logSize_ge_one n p
  have dp:0<logSize n p:=by linarith
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have b1:1≤(2*A)*((k:ℝ)+1):=one_le_mul_of_one_le_of_one_le (by linarith) (by simp)
  have b3:2*((k:ℝ)*A)≤((2*A)^3+E)*((k:ℝ)+1)^3:=by
    calc
      _ ≤ (2*A)*((k:ℝ)+1) := by nlinarith
      _ ≤ ((2*A)*((k:ℝ)+1))^3 := le_self_pow₀ b1 (by decide)
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  have c3:(2*((k:ℝ)*A))^3≤((2*A)^3+E)*((k:ℝ)+1)^3:=by
    calc
      _ ≤ ((2*A)*((k:ℝ)+1))^3 := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  have m3:E≤((2*A)^3+E)*((k:ℝ)+1)^3:=by
    have i:1≤((k:ℝ)+1)^3:=one_le_pow₀ (by simp)
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) i)
  dsimp
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 2*((k:ℝ)*A)*(√(logSize n p)/√n) := by ring
      _ ≤ ((2*A)^3+E)*((k:ℝ)+1)^3*rate n p := by
        rw [rate_sqrt_form]
        exact mul_le_mul b3 (div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) d1) (by positivity))
          (by positivity) (by positivity)
  · calc
      _ = (2*((k:ℝ)*A))^3*rate n p/n := by
        rw [rate_sqrt_form]
        have ee: √(logSize n p)^3=logSize n p*√(logSize n p):=by
          rw [pow_succ,Real.sq_sqrt dp.le]
        have ef: √(n:ℝ)^3=(n:ℝ)*√n:=by rw [pow_succ,Real.sq_sqrt np.le]
        rw [div_pow,mul_pow,mul_pow,ee,ef]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c3 rp.le) np.le
  · exact div_le_div_of_nonneg_right
      (mul_le_mul m3 (by nlinarith) (sq_nonneg _) (by positivity)) np.le
namespace Tiny

theorem budget_small {C:ℝ} (cn:0≤C) (l:ℕ) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (n p k:ℕ) [NeZero n] [NeZero p],
    1≤k → k≤truncOrder (rate n p) → rate n p ≤ δ →
    (C*((k:ℝ)+1)^l*rate n p ≤1 ∧
    C*((k:ℝ)+1)^l*rate n p^2 ≤ 1 ∧
    C*((k:ℝ)+1)^l*exp (((k:ℝ)+1)/16)*rate n p^2 ≤ 1) := by
  obtain ⟨δ,dp,h⟩:=order_small (by positivity:0<C+1) l
  refine ⟨min δ 1,by positivity,?_⟩
  intro n p k _ _ kn ku sr
  obtain ⟨hd,hu⟩:=le_min_iff.mp sr
  have rp:0<rate n p:=positive_rate n p
  have g:=h n p k kn ku hd
  have w:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one:C≤C+1)
        (by positivity:0≤((k:ℝ)+1)^l)) (exp_nonneg (((k:ℝ)+1)/16))) rp.le
  have v:=le_mul_of_one_le_right (by positivity:0≤C*((k:ℝ)+1)^l)
    (one_le_exp_iff.mpr (by positivity:0≤((k:ℝ)+1)/16))
  have t:=w.trans g
  have sqr:rate n p^2≤rate n p:=by rw [sq];exact mul_le_of_le_one_right rp.le hu
  have z:=(mul_le_mul_of_nonneg_right v rp.le).trans t
  exact ⟨z,(mul_le_mul_of_nonneg_left sqr (by positivity)).trans z,
    (mul_le_mul_of_nonneg_left sqr (by positivity)).trans t⟩

end Tiny
variable [NeZero n] [NeZero p]
def scalebill (n p:ℕ) (E:ℝ):=E*rate n p^2/n

theorem bills (cp:0<c) (rp:0<r) (ec:1≤E*c^4) (er:1≤E*r^2) :
    1≤scalebill n p E * (height n p c)^4 ∧ 1≤scalebill n p E * (ceiling n p r)^2 := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dn:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  unfold scalebill height ceiling
  rw [rate_squared, div_pow, mul_pow, show (4:ℕ)=2*2 by decide, pow_mul (√(n:ℝ)),
    pow_mul (√(logSize n p)), sq_sqrt np.le, sq_sqrt dp.le,div_pow,mul_pow,mul_pow,sq_sqrt dp.le]
  constructor
  · apply le_trans (b:=E*c^4*logSize n p) (one_le_mul_of_one_le_of_one_le ec dn)
    exact le_of_eq (by field_simp;ring)
  · exact er.trans_eq (by field_simp;ring)

theorem basic_cost (w1:1≤W) (kp:0<κ):
    ∃ A:ℝ, W≤A ∧ ∀(n p k:ℕ)[NeZero n][NeZero p],
      k*contourSize k κ ((W+1)*√(logSize n p))≤((k:ℝ)*A*√(logSize n p))^2 := by
  let Z:=2*((1/κ)/κ*(W+1)^2+1)
  have wn:=zero_le_one.trans w1
  have zn:0≤Z:=by unfold Z;positivity
  let A:=max W (√Z)
  have h:Z≤A^2:=(Real.sqrt_le_iff.mp (le_max_right W (√Z))).2
  refine ⟨A,le_max_left ..,?_⟩
  intro n p k _ _
  have dn:=logSize_ge_one n p
  have d:=zero_le_one.trans dn
  unfold contourSize
  rw [mul_pow,sq_sqrt d,mul_pow,sq_sqrt d,mul_pow]
  have l:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))) d
  unfold Z at l
  linarith only [l,mul_le_mul_of_nonneg_left dn (sq_nonneg (k:ℝ))]

theorem contribution (cp:0<c) (w1:1≤W) (sc:|s|≤W*√(logSize n p)) (small:rate n p≤c)
    (cu:c≤1) :
    √(logSize n p)*guardHeight n (height n p c) (ceiling n p c) s (logSize n p)≤
       (2+W)*c := by
  let D:=logSize n p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dn:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  have wn:=zero_le_one.trans w1
  have r:D/n ≤ c:=by
    apply le_trans (b:=rate n p^2)
    · rw [rate_squared]
      exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_right₀ dn (by decide : 1≤3)) np.le
    · exact (pow_le_pow_left₀ (positive_rate n p).le small 2).trans (by nlinarith)
  have sq:=sqrt_pos.mpr dp
  have eq: √D * guardHeight n (height n p c) (ceiling n p c) s D =
      c+(|s|/√D)/2*c^2+((|s|/√D)/2*(D/n)+c/√D) := by
    unfold height ceiling guardHeight
    change √D * (c*√(n:ℝ)/√D/√n + |s|/(2*n)*(c*√(n:ℝ)/√D)^2 + (|s|/2+√D*(c*n/(D*√D)))/n) = _
    rw [div_pow,mul_pow,sq_sqrt np.le,sq_sqrt dp.le]
    generalize he:√D = z
    have hz:0<z:=he ▸ sq
    have hz':z^2=D:=he ▸ sq_sqrt dp.le
    rw [←hz']
    field_simp
    <;> ring
  rw [eq]
  have w:|s|/√D/2≤W/2:=div_le_div_of_nonneg_right ((div_le_iff₀ sq).mpr sc) (by norm_num)
  have e:=mul_le_mul w (show c^2≤c by nlinarith) (sq_nonneg _) (by positivity)
  have l:=mul_le_mul w r (by positivity) (by positivity)
  have t:c/√D≤c:=div_le_self cp.le (Real.one_le_sqrt.mpr dn)
  linarith only [e,l,t]

theorem small_height (a1:1≤A) (w1:1≤W) (up:0<u) :
    ∃c E:ℝ, 0<c ∧ c≤1/2 ∧ u*c≤1/16 ∧ A*((2+W)*c)≤1/32 ∧
    1≤E ∧ 1≤E*c^4 ∧ 1≤E*c^2 := by
  have ap:=zero_lt_one.trans_le a1
  have wp:=zero_lt_one.trans_le w1
  let c:=min (1/2:ℝ) (min (1/16/u) (1/32/(A*(2+W))))
  have cp:0<c:=by unfold c;positivity
  have cu:c≤1/2:=min_le_left ..
  have b:= (le_div_iff₀' up).mp (show c≤1/16/u from (min_le_right ..).trans (min_le_left ..))
  have d:=(le_div_iff₀' (by positivity:0<A*(2+W))).mp
    (show c≤1/32/(A*(2+W)) from (min_le_right ..).trans (min_le_right ..))
  rw [mul_assoc] at d
  exact ⟨c,max 1 (max (1/c^4) (1/c^2)),cp,cu,b,d,le_max_left ..,
    (div_le_iff₀ (by positivity)).mp ((le_max_left ..).trans (le_max_right ..)),
    (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans (le_max_right ..))⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
