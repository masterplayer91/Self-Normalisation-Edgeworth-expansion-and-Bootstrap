import SelfNormalized.Section822Window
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
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}
variable {v:ℝ}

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
