import SelfNormalized.Section839IntPrice
import SelfNormalized.Section839IntHalf
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base EvenFit.Motion EvenFit.Moving
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open Section813

/-- Cost explicit in the tilt cap, score second moment and projected gap,
with no dependence on the dimension, sample size or tangent coefficient. -/
def profileCost (L A u ρ:ℝ) :=
  let σ:=1-exp (-2*L)*(1-(ρ+cushion ρ))/2
  intervalPrice (weight A ρ u) (√(π / ((1 - σ ^ 2) / (8 * u ^ 2)))) σ

theorem profileCost_pos (an:0≤A) (ru:ρ<1) : 0<profileCost L A u ρ :=
  lt_of_lt_of_le (lt_of_lt_of_le (by norm_num: (0:ℝ)<3) (weight_ge an ru)) (le_max_left ..)

/-- A projected gap for one coordinate and the centered square already
controls *every* tangent with an arbitrary small score displacement.
The band endpoint is selected before seeing the rows. -/
theorem profile_adjusted [NeZero n] [NeZero p]
    (j:Fin p) (g:Vec p→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L)
    (gap:projectedGap P 1 u ρ) (up:0<u) (r0:0≤ρ) (r1:ρ<1)
    (ln:0≤L) (an:0≤A) (sc:Score P f A) (bal:n≤3*m) (b:ℝ) :
    profile (Base.sample (rowTilt P g gm cap) m) (adjusted n b j f)
           (logSize n p^2/n) ≤ profileCost L A u ρ := by
  let Q:=rowTilt P g gm cap
  have cu:0<cushion ρ:=by unfold cushion;linarith
  have rc:ρ+cushion ρ<1:=by unfold cushion;linarith
  let σ:=1-exp (-2*L)*(1-(ρ+cushion ρ))/2
  have sn:0≤σ:=by
    have ee:exp (-2*L)≤1:=exp_le_one_iff.mpr (by linarith)
    have z:=mul_le_of_le_one_right (exp_nonneg (-2*L)) (show 1-(ρ+cushion ρ)≤1 by linarith)
    dsimp only [σ];linarith
  have su:σ<1:=sub_lt_self _ (div_pos (mul_pos (exp_pos _) (sub_pos.mpr rc)) (by norm_num))
  have dn:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  have hn:=NeZero.pos n
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have hm:0<m:=by omega
  have ep:0<logSize n p^2/n:=by positivity
  by_cases fine:mesh n p A ρ u ≤ 1
  case neg =>
    refine (profile_finite _ _ ep).2.1.trans ?_
    refine le_trans ?_ (le_max_left (weight A ρ u) _)
    rw [div_le_iff₀ ep,←mul_div_assoc]
    exact (le_of_not_ge fine)
  let v:=√(logSize n p)/√n
  let Y:=fun x:Vec p=>tangentValue b (x j)+v*f x
  let R:=cushion ρ/(v*(1+A))
  have vp:0<v:=by unfold v;positivity
  have rp:0<R:=by unfold R;positivity
  have ym:Measurable Y:=by have:=sc.meas;unfold Y tangentValue;fun_prop
  obtain ⟨lo,ok⟩:=interval_band an r1 up fine
  have cf(t:ℝ)(ht:u≤|t|)(tr:|t|≤R):
      ‖chf ((Q:Measure (Vec p)).map Y) t‖≤σ:=by
    rw [chf,integral_map ym.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
    change ‖SelfNormalized.Cramer.phi (Q:Measure (Vec p)) (fun y=>t*Y y)‖≤σ
    apply phase_tilt P (add_nonneg r0 cu.le) g gm cap _ (measurable_const.mul ym)
    apply perturb_gap sc gap up j b t v ht
    rw [abs_of_pos vp]
    exact (le_div_iff₀ (by positivity:0<v*(1+A))).mp tr
  have id(x:Rows m p):adjusted n b j f x = (∑i,Y (x i))/√n:=by
    unfold adjusted tangentHalf shift Y v
    rw [sum_add_distrib,←mul_sum]
    field_simp
    <;> ring_nf
    <;> rw [sq_sqrt np.le]
    <;> ring
  unfold profile
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  rw [div_le_iff₀ (by positivity)]
  simp_rw [id]
  exact (half_conc_of_range Q ym up sn su lo cf hm hn _ _ (abs_nonneg _)).trans
    (interval_price np bal (weight_ge an r1) dn sn su (sqrt_nonneg _) (abs_nonneg _) rp ok)

#print axioms profile_adjusted
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
