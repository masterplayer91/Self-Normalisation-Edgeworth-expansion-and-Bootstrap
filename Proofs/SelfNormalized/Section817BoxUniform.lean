import SelfNormalized.Section817BoxCubic
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
open Section813
variable {k p n m:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s d:ℝ}

def gate (k:ℕ) (b ρ L:ℝ):=
  4 + (2*b*√(k:ℝ)*(1+L))^2/(cushion ρ)^2 +
  26*k/(contraction b ρ/2) + 16*k*(1+L)/cushion ρ

theorem gate_implies [NeZero n] [NeZero p]
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (ln:0≤L)
    (useful:gate k b ρ L * (logSize n p^3/n)≤1) :
    4≤n ∧ 2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n ∧
    26*k*logSize n p≤contraction b ρ/2*n ∧ boxWidth n p k L ρ≤1:=by
  let D:=logSize n p
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have hp:=half_pos (contraction_pos bp rn ru)
  have dh:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dh
  have i {x:ℝ} (xn:0≤x) (xg:x≤gate k b ρ L) (j:ℕ) (jl:j≤3):x*D^j≤n:=by
    have z:gate k b ρ L*D^3≤n:=by
      rw [←mul_div_assoc,div_le_iff₀ pn,one_mul] at useful
      exact useful
    exact (mul_le_mul xg (pow_le_pow_right₀ dh jl) (by positivity) (xn.trans xg)).trans z
  have f:0≤(2*b*√(k:ℝ)*(1+L))^2/(cushion ρ)^2:=by positivity
  have t:0≤26*(k:ℝ)/(contraction b ρ/2):=by positivity
  have w:0≤16*(k:ℝ)*(1+L)/cushion ρ:=by positivity
  refine ⟨?_,?_,?_,?_⟩
  · have g:=i (by norm_num: (0:ℝ)≤4) (by unfold gate;linarith only [f,t,w]) 0 (by decide)
    rw [pow_zero,mul_one] at g
    exact_mod_cast g
  · have g:=i f (by unfold gate;linarith only [t,w]) 1 (by decide)
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at g
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (cushion ρ),sq_sqrt pn.le]
    change (2*b*(√(k:ℝ)*√D*(1+L)))^2≤_
    rw [show 2*b*(√(k:ℝ)*√D*(1+L))=2*b*√(k:ℝ)*(1+L)*√D by ring,mul_pow,sq_sqrt dp.le]
    exact g.trans_eq (mul_comm ..)
  · have g:=i t (by unfold gate;linarith only [f,w]) 1 (by decide)
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hp] at g
    exact g.trans_eq (mul_comm ..)
  · have g:=i w (by unfold gate;linarith only [f,t]) 2 (by decide)
    rw [boxWidth,←mul_div_assoc,div_le_iff₀ pn,one_mul]
    exact g

/-- The absolute comparison is uniform in the sample size and ambient
dimension for a bounded test box and a fixed number of selected columns. -/
theorem uniform_correlation_box [NeZero k]
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (wo:1≤W) (ln:0≤L) (mn:0≤M) (l u:Vec k):
    ∃C:ℝ,0<C ∧ ∀ (n p m:ℕ) [NeZero n] [NeZero p]
      (P:ProbabilityMeasure (Vec p)),dataClass P M κ U → projectedGap P m b ρ →
      ∀(J:Fin k ↪ Fin p), k≤m → ∀(H:Matrix (Fin p) (Fin p) ℝ) (g s:ℝ),
      rhoEnergy M H / g^2 ≤ L * logSize n p → |s|≤W*√(logSize n p) →
      |rawBox n P J s (Section811.rowSumH (linH0Row n P H g)) l u -
        rawBox n P J s (fun _=>0) l u| ≤ C*(logSize n p^3/n):=by
  let A:=max (gate k b ρ L) (boxConstant k W L M b ρ l u)
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro n p m _ _ P data cr J km H g s bd sh
  have pos:0≤logSize n p^3/n:=by have:=logSize_ge_one n p;have:=zero_lt_one.trans_le this;positivity
  by_cases fine:gate k b ρ L * (logSize n p^3/n)≤1
  · obtain ⟨nn,fit,bulk,sm⟩:=gate_implies bp rn ru ln fine
    exact (correlation_box_cubic nn data cr J km H g bd bp rn ru fit bulk wo ln mn sh l u sm).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) pos)
  refine le_trans (b:=1) ?_ ((le_of_not_ge fine).trans
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) pos))
  unfold rawBox
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

end OrdinaryWildThreeHalves.EvenFit.Motion
