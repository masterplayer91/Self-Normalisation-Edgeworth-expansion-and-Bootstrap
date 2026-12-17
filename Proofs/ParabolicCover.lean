import JitterRootStability
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalTube
open EmpiricalJitterRoot
def pt (a b:ℝ):ℂ:=(a:ℂ)+(b:ℂ)*Complex.I
def lift₂ (z:ℝ):ℂ:=pt z (z^2)
def curve (t v:ℝ):ℂ:=pt (t*v) (v^2)
def loc {n:ℕ}(x:Fin n→ℝ):ℂ:=∑i,lift₂ (x i)

private theorem pt_dist (a b c d:ℝ):dist (pt a b) (pt c d)≤|a-c|+|b-d|:=by
  rw [dist_eq_norm,show pt a b - pt c d= ((a-c:ℝ):ℂ)+((b-d:ℝ):ℂ)*Complex.I by unfold pt;push_cast;ring]
  exact (norm_add_le ..).trans_eq (by simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs])

theorem curve_lipschitz {v w V:ℝ}(vl:0≤v)(vu:v≤V)(wl:0≤w)(wu:w≤V)(t:ℝ):
    dist (curve t v) (curve t w)≤(|t|+2*V)*|v-w|:=by
  apply (pt_dist ..).trans
  rw [←mul_sub,two_mul,show v^2-w^2=(v+w)*(v-w) by ring,abs_mul,abs_mul,abs_of_nonneg (add_nonneg vl wl),add_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr (add_le_add vu wu)) (abs_nonneg (v-w))]

theorem loc_eq {n:ℕ}(x:Fin n→ℝ):loc x=pt (∑i,x i) ((length x)^2):=by
  have h:(length x)^2=∑i,(x i)^2:=sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
  simp [loc,lift₂,pt,h,sum_add_distrib,←sum_mul]

theorem root_times {n:ℕ}(x:Fin n→ℝ):Deletion.root x*length x=∑i,x i:=by
  change ((∑i,x i)/length x)*length x=_
  by_cases hz:length x=0
  · have h:=normsum x
    rw [hz,mul_zero] at h
    simp [hz,abs_nonpos_iff.mp h]
  exact div_mul_cancel₀ _ hz

/-- Parametrizing the parabola by the column's Euclidean norm handles even the
zero denominator and uses only O(V/h) balls. The lift is in the raw sum units. -/
theorem cover {n:ℕ}(x:Fin n→ℝ){t δ V h:ℝ}(hp:0<h)(dp:0≤δ)(vb:length x≤V)
    (hit:|Deletion.root x-t|≤δ):
    ∃k:Fin (⌊V/h⌋₊+1),dist (loc x) (curve t ((k:ℕ)*h)) ≤ δ*V+(|t|+2*V)*h:=by
  let v:=length x
  have v0:0≤v:=sqrt_nonneg _
  let k:=⌊v/h⌋₊
  have ku:k≤⌊V/h⌋₊:=Nat.floor_mono (div_le_div_of_nonneg_right vb hp.le)
  let w:ℝ:=(k:ℝ)*h
  have wl:0≤w:=by dsimp [w];positivity
  have wv:w≤v:=(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg v0 hp.le))
  have near:|v-w|≤h:=by
    rw [abs_of_nonneg (sub_nonneg.mpr wv)]
    have e: v<((k:ℝ)+1)*h:=(div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (v/h))
    dsimp [w];linarith
  have bound:dist (loc x) (curve t v)≤δ*V:=by
    rw [loc_eq]
    apply (pt_dist ..).trans
    change |(∑i,x i)-t*v|+|v^2-v^2|≤_
    rw [sub_self,abs_zero,add_zero,←root_times x]
    change |Deletion.root x*v-t*v|≤_
    rw [←sub_mul,abs_mul,abs_of_nonneg v0]
    exact mul_le_mul hit vb v0 dp
  refine ⟨⟨k,Nat.lt_succ_of_le ku⟩,(dist_triangle _ (curve t v) _).trans (add_le_add bound ?_)⟩
  exact (curve_lipschitz v0 vb wl (wv.trans vb) t).trans (mul_le_mul_of_nonneg_left near (by linarith [abs_nonneg t]))

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.cover
