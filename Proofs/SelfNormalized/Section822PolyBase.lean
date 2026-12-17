import SelfNormalized.Section822Budget
open Real
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
set_option maxHeartbeats 2000000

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
end OrdinaryWildThreeHalves.EvenFit.Signed
