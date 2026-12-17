import SelfNormalized.Section820OneBound
import SelfNormalized.Section814ColTail
import SelfNormalized.Section820Spike
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811 RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

def cubicCost (B:ℝ):=B^3 + 2 * exp 1 * B * (B^2+1) + (B^2+1)^2

theorem col_tail_cubic (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (a : Vec n) {s ε : ℝ} (se:s*ε≤1) (small:16*(B^2+1)^2*ε^2*s^2≤1) (hs : 0 < s) (hε : 0 < ε) (hunit : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, |a i| ≤ ε) (hτ : s * ε * B ≤ 1) (hκ : s ^ 2 * ε ^ 2 * (B ^ 2 + 1) ≤ 1) :
    (sample ν n).real {w | s < linW a w / Real.sqrt (1 + quadQ a w)} ≤ 4*exp (-(s^2/2)+cubicCost B*s^3*(∑i,|a i|^3)) := by
  have h := col_tail_split ν weights a hs
  have hτ' : ∀ i, |s * a i| * B ≤ 1 := fun i => by
    rw [abs_mul, abs_of_pos hs]
    calc s * |a i| * B ≤ s * ε * B := by gcongr; exact ha i
      _ ≤ 1 := hτ
  have ha2 : ∀ i, a i ^ 2 ≤ ε ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have hκ' : ∀ κ, 0 ≤ κ → κ ≤ s → ∀ i, |(-(s * κ)) * a i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun κ h0 h1 i => by
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hs.le h0), abs_of_nonneg (sq_nonneg _)]
    calc s * κ * a i ^ 2 * (B ^ 2 + 1) ≤ s * s * ε ^ 2 * (B ^ 2 + 1) := by
          have := ha2 i
          have hB2 : 0 ≤ B ^ 2 + 1 := by positivity
          have : κ * a i ^ 2 ≤ s * ε ^ 2 := mul_le_mul h1 this (sq_nonneg _) hs.le
          have := mul_le_mul_of_nonneg_left this hs.le
          nlinarith
      _ = s ^ 2 * ε ^ 2 * (B ^ 2 + 1) := by ring
      _ ≤ 1 := hκ
  have s3 : ∑ i, |a i| ^ 3 ≤ ε := by
    calc ∑ i, |a i| ^ 3 ≤ ∑ i, ε * a i ^ 2 := sum_le_sum fun i _ => by
          rw [show |a i| ^ 3 = |a i| * |a i| ^ 2 by ring, sq_abs]
          exact mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
      _ = ε := by rw [← mul_sum, hunit, mul_one]
  have s4 : ∑ i, a i ^ 4 ≤ ε ^ 2 := by
    calc ∑ i, a i ^ 4 ≤ ∑ i, ε ^ 2 * a i ^ 2 := sum_le_sum fun i _ => by
          rw [show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (ha2 i) (sq_nonneg _)
      _ = ε ^ 2 := by rw [← mul_sum, hunit, mul_one]
  let W:ℝ:=∑i,|a i|^3
  let V:ℝ:=∑i,a i^4
  have hZ := tiltNorm_prod_le weights hB s a hτ'
  rw [hunit, mul_one, abs_of_pos hs] at hZ
  have mgf : ∀ κ, 0 ≤ κ → κ ≤ s →
      ∫ w, Real.exp (s * linW a w + (-(s * κ)) * quadQ a w) ∂sample ν n ≤
        Real.exp (s ^ 2 / 2 + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * W +
          s ^ 4 * (B ^ 2 + 1) ^ 2 * V) := fun κ h0 h1 => by
    have q := quad_mgf_le ν weights hB s (-(s * κ)) a hτ' (hκ' κ h0 h1)
    refine q.trans ?_
    have hZ0 : 0 ≤ ∏ i, tiltNorm ν (s * a i) :=
      prod_nonneg fun i _ => (tiltNorm_pos ν _ weights).le
    calc (∏ i, tiltNorm ν (s * a i)) * Real.exp ((-(s * κ)) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4 +
          |-(s * κ)| * |s| * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |a i| ^ 3)
        ≤ Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * ∑ i, |a i| ^ 3) *
          Real.exp (s ^ 4 * (B ^ 2 + 1) ^ 2 * V +
            s ^ 3 * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * W) := by
          refine mul_le_mul hZ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
          rw [abs_neg, abs_of_nonneg (mul_nonneg hs.le h0), abs_of_pos hs]
          have hk2 : (s * κ) ^ 2 ≤ s ^ 4 := by
            rw [show s ^ 4 = (s * s) ^ 2 by ring]
            exact pow_le_pow_left₀ (mul_nonneg hs.le h0) (mul_le_mul_of_nonneg_left h1 hs.le) 2
          have hk : s * κ * s ≤ s ^ 3 := by nlinarith
          have hc : 0 ≤ 2 * Real.exp 1 * B * (B ^ 2 + 1) := by positivity
          have hs4 : 0 ≤ ∑ i, a i ^ 4 := sum_nonneg fun i _ => by positivity
          have hs3 : 0 ≤ ∑ i, |a i| ^ 3 := sum_nonneg fun i _ => by positivity
          rw [neg_sq]
          have e1 : (s * κ) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4 ≤ s ^ 4 * (B ^ 2 + 1) ^ 2 * V := by
            have := mul_le_mul hk2 (le_refl V) hs4 (by positivity)
            nlinarith [sq_nonneg (B ^ 2 + 1)]
          have e2 : s * κ * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |a i| ^ 3 ≤
              s ^ 3 * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * W := by
            have := mul_le_mul hk (le_refl W) hs3 (by positivity)
            nlinarith
          linarith
      _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : s ^ 3 * B ^ 3 * ∑ i, |a i| ^ 3 ≤ s ^ 3 * B ^ 3 * W :=
            mul_le_mul_of_nonneg_left (le_refl W) (by positivity)
          nlinarith
  have hq := half_tail ν weights hB a (M := ε ^ 2) (by positivity) ha2 s4
  have m1 := mgf (s / 4) (by positivity) (by linarith)
  have m2 := mgf (3 * s / 4) (by positivity) (by linarith)
  refine h.trans ?_
  have he : Real.exp (-(s * s)) * (Real.exp (s ^ 2 / 2 + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) *
      s ^ 3 * W + s ^ 4 * (B ^ 2 + 1) ^ 2 * V) + Real.exp (s ^ 2 / 2 +
      (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * W + s ^ 4 * (B ^ 2 + 1) ^ 2 * V)) =
      2 * Real.exp (-(s ^ 2 / 2) + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * W +
        s ^ 4 * (B ^ 2 + 1) ^ 2 * V) := by
    rw [← two_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hm : Real.exp (-(s * s)) * ((∫ w, Real.exp (s * linW a w + (-(s * (s / 4))) * quadQ a w)
      ∂sample ν n) + ∫ w, Real.exp (s * linW a w + (-(s * (3 * s / 4))) * quadQ a w) ∂sample ν n) ≤
      2 * Real.exp (-(s ^ 2 / 2) + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * W +
        s ^ 4 * (B ^ 2 + 1) ^ 2 * V) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (add_le_add m1 m2) (Real.exp_pos _).le

  have st:s*V≤W:=by
    unfold V W;rw [mul_sum]
    refine sum_le_sum fun i _=>?_
    have h: s*|a i|≤1:=(mul_le_mul_of_nonneg_left (ha i) hs.le).trans se
    rw [show s*a i^4=s * |a i| * |a i|^3 by rw [mul_assoc,←pow_succ', show |a i|^4=a i^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]]]
    exact mul_le_of_le_one_left (by positivity) h
  have b:s^2 ≤ 1/(16*((B^2+1)^2*ε^2)):=by
    rw [le_div_iff₀ (by positivity)]
    linarith only [small]
  have x:0≤cubicCost B*s^3*W:=by
    have wn:0≤W:=sum_nonneg fun i _=>by positivity
    unfold cubicCost;positivity
  have l₁:Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * ε ^ 2)))) ≤
      exp (-(s^2/2)+cubicCost B*s^3*W):=Real.exp_le_exp.mpr (by linarith only [b,x,sq_nonneg s])
  have l₂:Real.exp (-(s ^ 2 / 2) + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * W +
        s ^ 4 * (B ^ 2 + 1) ^ 2 * V) ≤ exp (-(s^2/2)+cubicCost B*s^3*W):=by
    apply Real.exp_le_exp.mpr
    unfold cubicCost
    linarith only [mul_le_mul_of_nonneg_left st (show 0≤s^3*(B^2+1)^2 by positivity)]
  change _ ≤ 4 * exp (-(s^2/2)+cubicCost B*s^3*W)
  linarith only [hm,hq,l₁,l₂]

end OrdinaryWildThreeHalves.EvenFit.One
