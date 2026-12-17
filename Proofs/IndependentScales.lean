import IndependentHeight
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification RowCoefficient GrowingGaussian Real Filter
open scoped BigOperators Topology

def rowU (q:ℝ)(n:ℕ):ℝ:=((n:ℝ)^((q-2)/2))⁻¹
def rowV (z:ℝ)(n:ℕ):ℝ:=z^2/(n:ℝ)
def rowW (z:ℝ)(n:ℕ):ℝ:=z/(√(n:ℝ))
def errorScale (q z:ℝ)(n p:ℕ):ℝ:= tailScale n p q+(z*wScale n p)^2

theorem scaleAlgebra {n p:ℕ}(hp:0<p)(q z K:ℝ):
    logBudget p q (K*rowU q n) (K*rowV z n) (K*rowW z n)=
      (exp 36*K)*(errorScale q z n p+z*wScale n p) ∧
    logBudget p q (K*rowU q n) (K*rowV z n) 0=(exp 36*K)*errorScale q z n p:=by
  have sq:=wSquared (n:=n) hp
  unfold logBudget errorScale rowU rowV rowW tailScale
  rw [mul_pow,sq,wScale]
  constructor <;> ring

theorem fracSmallFloor {n p:ℕ}(hn:0<n)(hp:0<p){q:ℝ}(q2:2≤q)(q4:q≤4):
    ((n:ℝ)^2)⁻¹≤tailScale n p q:=by
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have e1:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have eq:1≤(ell p)^(q/2):=one_le_rpow e1 (by linarith)
  have nq:(n:ℝ)^((q-2)/2)≤(n:ℝ)^2:=by
    simpa only [Real.rpow_natCast] using rpow_le_rpow_of_exponent_le n1 (show (q-2)/2≤((2:ℕ):ℝ) by linarith)
  rw [←one_div,tailScale]
  apply div_le_div₀ (by linarith) eq (rpow_pos_of_pos (by exact_mod_cast hn) _) nq

theorem remoteWeights {n p:ℕ}(hn:0<n)(hp:0<p){q z K:ℝ}(q2:2≤q)(q4:q≤4)
    (z0:0≤z)(z1:z≤1)(K0:0≤K):
    (p:ℝ)*remoteFloor (K*rowW z n) (height n p)≤(2+K*exp 9)*tailScale n p q:=by
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have sq1:1≤√(n:ℝ):=by rw [Real.le_sqrt (by norm_num) (by linarith)];simpa using n1
  have w0:0≤rowW z n:=div_nonneg z0 (sqrt_nonneg _)
  have w1:rowW z n≤1:=by unfold rowW;exact (div_le_one (by linarith)).2 (z1.trans sq1)
  apply (floorAtHeight hn hp (mul_nonneg K0 w0)).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul _ (fracSmallFloor hn hp q2 q4) (by positivity) (by positivity)
  gcongr
  exact mul_le_of_le_one_right K0 w1

theorem heightBudget {n p:ℕ}(hn:0<n)(hp:0<p){q z K:ℝ}(q0:0≤q)(q6:q≤6)
    (z0:0≤z)(z1:z≤1)(K0:0≤K):
    rowBudget q (K*rowU q n) (K*rowV z n) (K*rowW z n) (height n p)≤
     (5:ℝ)^6*K*(errorScale q z n p+z*wScale n p+
       ((1+log (n:ℝ))^(q/2)/(n:ℝ)^((q-2)/2)+(1+log (n:ℝ))^3/(n:ℝ)+
        (1+log (n:ℝ))^(3/2:ℝ)/√(n:ℝ))):=by
  have n0:0<(n:ℝ):=by exact_mod_cast hn
  have ln:0≤log (n:ℝ):=log_nonneg (by exact_mod_cast hn)
  have U:=heightPowers hn hp q0 q6
  have V:=heightPowers hn hp (r:=6) (by norm_num) le_rfl
  have W:=heightPowers hn hp (r:=3) (by norm_num) (by norm_num)
  rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,show ((6:ℕ):ℝ)/2=((3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast] at V
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at W
  have b1:=mul_le_mul_of_nonneg_left U (show 0≤K*rowU q n by unfold rowU;positivity)
  have b2:=mul_le_mul_of_nonneg_left V (show 0≤K*rowV z n by unfold rowV;positivity)
  have b3:=mul_le_mul_of_nonneg_left W (show 0≤K*rowW z n by unfold rowW;positivity)
  have a:0≤K*((1+log (n:ℝ))^3/(n:ℝ)):=by positivity
  have b:0≤K*((1+log (n:ℝ))^(3/2:ℝ)/√(n:ℝ)):=by positivity
  have z2:z^2≤1:=by nlinarith [mul_nonneg z0 (sub_nonneg.mpr z1)]
  have a1:=mul_le_of_le_one_left a z2
  have b1':=mul_le_of_le_one_left b z1
  apply (add_le_add (add_le_add b1 b2) b3).trans
  unfold errorScale;rw [mul_pow,wSquared hp]
  dsimp [tailScale,wScale,rowU,rowV,rowW] at *
  ring_nf at a1 b1' ⊢
  linarith only [a1,b1']

theorem transient {q:ℝ}(q2:2<q):
    Tendsto (fun n:ℕ=>(1+log (n:ℝ))^(q/2)/(n:ℝ)^((q-2)/2)+(1+log (n:ℝ))^3/(n:ℝ)+
        (1+log (n:ℝ))^(3/2:ℝ)/√(n:ℝ)) atTop (𝓝 0):=by
  have u:=logRate (q/2) ((q-2)/2) (by linarith) (by linarith)
  have v:=logRate 3 1 (by norm_num) (by norm_num)
  have w:=logRate (3/2) (1/2) (by norm_num) (by norm_num)
  simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one,←sqrt_eq_rpow,zero_add] using (u.add v).add w

end SelfNormalized.IndependentExpansion
