import SelfNormalized.Section837Trial
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {v : Fin n → ℝ} {s β : ℝ}
open Base
def squaresNoise (v : Fin n → ℝ) := fun i => v i^2 - 1

theorem transformed_mean [NeZero n] (g : ℝ → ℝ) (gm : Measurable g) (gz : (∫ z,g z ∂(ν:Measure ℝ)) = 0)
    (gb : ∀ᵐ z ∂(ν:Measure ℝ), |g z| ≤ B) (dp : 0 < D)
    (x : Rows n p) :
    (sample ν n).real {w | (fun i => g (w i)) ∈ meanBad D B x} ≤ (p:ℝ)*(2*exp (-9*D)) := by
  have h (j : Fin p) : (sample ν n).real
      {w | 6*√(D*meanScale B x j) ≤ |rawTotal (draw x (fun i => g (w i))) j|} ≤ 2*exp (-9*D) := by
    let f := fun i (z : ℝ) => g z*centered x i j
    let b := fun i => B*|centered x i j|
    have fm (i) : Measurable (f i) := by unfold f; fun_prop
    have fb (i) : ∀ᵐ z ∂(ν:Measure ℝ), |f i z| ≤ b i := by
      filter_upwards [gb] with z hz
      unfold f b
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    have fz (i) : (∫ z,f i z ∂(ν:Measure ℝ)) = 0 := by
      unfold f;rw [integral_mul_const,gz,zero_mul]
    have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have nn : 0 ≤ rawEnergy (centered x) j := sum_nonneg (fun _ _ => sq_nonneg _)
    have vp : 0 < meanScale B x j := by unfold meanScale; positivity
    have e : (∑ i,b i^2) = B^2*rawEnergy (centered x) j := by
      unfold b rawEnergy
      simp_rw [mul_pow,sq_abs,←mul_sum]
    have cap : (∑ i,b i^2) ≤ meanScale B x j := by
      unfold meanScale;rw [e];linarith only [nn,np,mul_nonneg (sq_nonneg B) np.le]
    exact product_tail ν f b fm fb fz vp cap dp
  simp only [meanBad,Set.mem_setOf_eq]
  rw [Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun j _ => h j)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]


theorem square_mean_price [NeZero n] [NeZero p] (wt : boundedWeights ν B) (x : Rows n p) :
    (Base.sample ν n).real {w | squaresNoise w ∈ meanBad (logSize n p) (B^2+1) x} ≤
      4*(logSize n p^3/n) := by
  have square : Integrable (fun z : ℝ => z^2) (ν : Measure ℝ) := by
    by_contra hn
    have eq := wt.2.1
    rw [integral_undef hn] at eq
    norm_num at eq
  have gz : (∫ z,z^2-1 ∂(ν:Measure ℝ)) = 0 := by
    rw [integral_sub square (integrable_const _),wt.2.1,integral_const]
    simp
  refine (transformed_mean (ν:=ν) (B:=B^2+1) (fun z => z^2-1) (by fun_prop) gz ?_
    (zero_lt_one.trans_le (logSize_ge_one n p)) x).trans exp_squares
  filter_upwards [wt.2.2] with z h
  have a := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at a
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z]

theorem multiplier_mean [NeZero n] (dd : 1 ≤ D) (ok : v ∉ meanBad D B x) (j : Fin p) :
    D*(rawTotal (draw x v) j/n)^2 ≤ centerCoef B * colRisk D x j := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have dn := dd
  have dp := zero_lt_one.trans_le dn
  have nn : 0 ≤ rowFourth x j := sum_nonneg fun _ _ => by positivity
  have l : rawTotal (draw x v) j ^ 2 ≤ centerCoef B*D*(n+rowFourth x j) := by
      have h : |rawTotal (draw x v) j| < 6*√(D*meanScale B x j) :=
        lt_of_not_ge (fun t => ok ⟨j,t⟩)
      have vp : 0 ≤ meanScale B x j := by unfold meanScale rawEnergy;positivity
      have a := pow_le_pow_left₀ (abs_nonneg _) h.le 2
      rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at a
      have v : (n:ℝ)+rawEnergy (centered x) j ≤ 16*(n+rowFourth x j) :=
        by linarith only [np,raw_bound (centered x) j,center_power x j]
      unfold meanScale at a
      unfold centerCoef
      linarith only [a,mul_le_mul_of_nonneg_left v (show 0 ≤ D*(1+B^2) by positivity),
        show 0 ≤ D*(n+rowFourth x j) by positivity]
  rw [div_pow,←mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l dp.le) (sq_nonneg (n:ℝ))).trans ?_
  calc
    _ = D^2*(centerCoef B*(n+rowFourth x j))/(n:ℝ)^2 := by ring
    _ ≤ D^3*(centerCoef B*(n+rowFourth x j))/(n:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ dn (by decide))
        (by unfold centerCoef;positivity)
    _ = _ := by unfold colRisk;field_simp;ring

#print axioms square_mean_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
