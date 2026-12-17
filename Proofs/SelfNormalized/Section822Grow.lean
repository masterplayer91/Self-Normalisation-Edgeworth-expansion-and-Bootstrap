import SelfNormalized.Section822Bounds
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
variable {K B E c R u:ℝ}
variable [NeZero n] [NeZero p]

theorem leading_nn (kn:0≤K) (en:0≤E) (rn:0≤R) (c:ℝ) :
    0≤leading c K E R := by
  have t:=fare_nn c kn en rn 4
  unfold leading;positivity

theorem grow (kn:0≤K) (en:0≤E) (rn:0≤R) (c:ℝ) (uu:1≤u) :
    leading c (K*u) E R ≤ leading c K E R*u^6 := by
  have un:=zero_le_one.trans uu
  have cn:=cost_nn c
  have t(i:ℕ):fare c (K*u) E R i ≤ fare c K E R i * u^i := by
    have f:=mul_le_mul_of_nonneg_left (le_mul_of_one_le_right en (one_le_pow₀ uu (n:=i)))
      (mul_nonneg cn rn)
    unfold fare
    rw [←mul_assoc (2:ℝ) K u,mul_pow (2*K)]
    linarith only [f]
  have q:=pow_le_pow_left₀ (fare_nn c (mul_nonneg kn un) en rn 3) (t 3) 2
  have e:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ uu (by decide:4≤6))
    (add_nonneg (fare_nn c kn en rn 4) (show 0≤16*K^4 by positivity))
  unfold leading
  linarith only [mul_le_mul_of_nonneg_left e (exp_nonneg 1),
    mul_le_mul_of_nonneg_left (t 4) (exp_nonneg 1),
    mul_le_mul_of_nonneg_left q (sq_nonneg (exp 1))]

theorem scale_freq {s D:ℝ} {θ:Vec k} (ku:(k:ℝ)≤K)
    (w:Scale (contour θ 0) s D K) (t:Vec k) :
    Scale (contour θ t) s D (2*K*(1+energy t)) := by
  have ep:=e_non t
  have kn:=w.nonneg
  have l:K≤2*K*(1+energy t):=by nlinarith
  refine ⟨?_,w.level.trans l,w.score.trans l⟩
  have eq(j:Fin k): contour θ t j = contour θ 0 j + imag (t j) :=by simp [contour,waveArgument,imag]
  have ex(j:Fin k):|t j| ≤ 1+energy t:=by
    have a:t j^2≤energy t:=single_le_sum (f:=fun j=>t j^2) (fun i _=>sq_nonneg _) (mem_univ j)
    nlinarith [sq_abs (t j),sq_nonneg (|t j|-1/2)]
  refine (sum_le_sum fun j _=>show ‖contour θ t j‖≤‖contour θ 0 j‖+(1+energy t) by
    rw [eq];exact (norm_add_le ..).trans (add_le_add_left ((imag_norm _).le.trans (ex j)) _)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith only [w.wave,mul_le_mul_of_nonneg_right ku (show 0≤1+energy t by positivity),
    mul_nonneg kn ep]

end OrdinaryWildThreeHalves.EvenFit.Signed
