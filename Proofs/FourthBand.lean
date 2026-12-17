import ExplicitPopulation
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Real PopulationAssembly

theorem fourthTail {n p:ℕ} (hp:0<p):tailScale n p 4=(ell p)^2/n:=by
  norm_num [tailScale]

/-- The logarithm in the fourth-moment rate costs at most (1+log n)^5. -/
theorem fourthLogCut {n p:ℕ} (hn:0<n)(hp:0<p):
    logCut (tailScale n p 4+(ell p)^3/n)≤1+log n:=by
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have nn:0<(n:ℝ):=by positivity
  have l1:1≤ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have r:1/(n:ℝ)≤tailScale n p 4+(ell p)^3/n:=by
    rw [fourthTail hp,←add_div];gcongr; nlinarith [sq_nonneg (ell p),(one_le_pow₀ l1 : 1≤(ell p)^3)]
  have pos:0<tailScale n p 4+(ell p)^3/n:=lt_of_lt_of_le (by positivity) r
  have inv:(tailScale n p 4+(ell p)^3/n)⁻¹≤n:=by
    rw [inv_le_iff_one_le_mul₀ pos];simpa [nn.ne',mul_comm] using mul_le_mul_of_nonneg_right r nn.le
  exact add_le_add_left (max_le (log_nonneg n1) (log_le_log (inv_pos.mpr pos) inv)) 1

/-- Elementary absorption, with a dimension-independent finite constant for every beta>0. -/
theorem fifthLog {x β:ℝ}(x1:1≤x)(bp:0<β):
    (1+log x)^5≤(1+5/β)^5*x^β:=by
  have xp:0<x:=by linarith
  let t:=β/5
  have tp:0<t:=by dsimp [t];positivity
  have r1:1≤x^t:=one_le_rpow x1 tp.le
  have et:t*log x≤x^t:=by rw [rpow_def_of_pos xp];nlinarith only [add_one_le_exp (log x*t)]
  have lt:log x≤(5/β)*x^t:=by
    have v:log x≤x^t/t:=(le_div_iff₀ tp).mpr (mul_comm (log x) t ▸ et)
    calc _ ≤ x^t/t := v
         _ = _ := by dsimp [t];ring
  have w:1+log x≤(1+5/β)*x^t:=by nlinarith only [lt,r1]
  calc _≤((1+5/β)*x^t)^5:=pow_le_pow_left₀ (by linarith [log_nonneg x1]) w 5
       _=(1+5/β)^5*x^β:=by rw [mul_pow,←rpow_natCast (x^t),←rpow_mul xp.le];congr 2;dsimp [t];ring

/-- Fourth-moment rate on each fixed exponential band. This is purely algebraic and
therefore preserves the class quantifiers of the general rectangle rate. -/
theorem fourthBand {n p:ℕ} {β:ℝ}(hn:0<n)(hp:0<p)(bp:0<β)(band:(n:ℝ)^β≤ell p):
    (ell p)^3/n+tailScale n p 4*(logCut (tailScale n p 4+(ell p)^3/n))^(4+1:ℝ)≤
    (1+(1+5/β)^5)*((ell p)^3/n):=by
  let D:=logCut (tailScale n p 4+(ell p)^3/n)
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have ep:0≤ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have d0:0≤D:=by dsimp [D,logCut];linarith [le_max_left (0:ℝ) (log (tailScale n p 4+(ell p)^3/n)⁻¹)]
  have d5:D^5≤(1+5/β)^5*ell p:=
    (pow_le_pow_left₀ d0 (fourthLogCut hn hp) 5).trans ((fifthLog n1 bp).trans (mul_le_mul_of_nonneg_left band (by positivity)))
  change (ell p)^3/n+tailScale n p 4*D^(4+1:ℝ)≤_
  rw [fourthTail hp,show (4+1:ℝ)=(5:ℕ) by norm_num,rpow_natCast]
  calc _≤(ell p)^3/n+((ell p)^2/(n:ℝ))*((1+5/β)^5*ell p):=by gcongr
       _=_:=by ring
end SelfNormalized.RowCoefficient
