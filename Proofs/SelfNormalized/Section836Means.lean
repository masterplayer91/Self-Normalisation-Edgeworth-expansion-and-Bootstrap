import SelfNormalized.Section836Budget
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {x y : Rows n p} {d : Fin p → ℝ}

def centerCoef (B : ℝ) := 400+576*(1+B^2)
def fourthFactor (B : ℝ) := 1+16*B^4

theorem raw_four [NeZero n] (fit : admissibleFit x y D B) (j : Fin p) :
    rowFourth y j ≤ fourthFactor B * rowFourth x j := by
  have h : 0 ≤ rowFourth x j := sum_nonneg fun _ _ => by positivity
  rcases fit with rfl|⟨w,bw,_,_,rfl⟩
  · exact le_mul_of_one_le_left h (by unfold fourthFactor; simp;positivity)
  have v : rowFourth (draw x w) j ≤ B^4 * rowFourth (centered x) j := by
    unfold rowFourth draw weighted
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have a := pow_le_pow_left₀ (abs_nonneg _) (bw i) 4
    rwa [show |w i|^4 = (w i)^4 by rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]] at a
  unfold fourthFactor
  linarith only [v,h,mul_le_mul_of_nonneg_left (center_power x j) (show 0 ≤ B^4 by positivity)]

theorem raw_bound (x : Rows n p) (j : Fin p) :
    rawEnergy x j ≤ n+rowFourth x j := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    (show (x i j)^2 ≤ 1+(x i j)^4 by nlinarith only [sq_nonneg ((x i j)^2-1),sq_nonneg (x i j)]))
  rwa [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h

theorem mean_budget [NeZero n] (dn : 1 ≤ D) (good : x ∉ originalBad M D)
    (fit : admissibleFit x y D B) (j : Fin p) :
    D*(rawTotal y j/n)^2 ≤ centerCoef B * colRisk D x j := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have dp := zero_lt_one.trans_le dn
  have nn : 0 ≤ rowFourth x j := sum_nonneg fun _ _ => by positivity
  have l : rawTotal y j ^ 2 ≤ centerCoef B*D*(n+rowFourth x j) := by
    rcases fit with e|⟨w,_,_,me,rfl⟩
    · subst y
      have h : (rawTotal x j)^2 ≤ 100*D*(1+n*1+rawEnergy x j) :=
        le_of_not_gt (fun b => good (Set.mem_iUnion.mpr ⟨j,Or.inl b⟩))
      have v : 1+n*1+rawEnergy x j ≤ 4*((n:ℝ)+rowFourth x j) :=
        by linarith only [no,nn,raw_bound x j]
      unfold centerCoef
      linarith only [h,mul_le_mul_of_nonneg_left v dp.le,
        show 0 ≤ (1+B^2)*D*(n+rowFourth x j) by positivity]
    · have h : |rawTotal (draw x w) j| < 6*√(D*meanScale B x j) :=
        lt_of_not_ge (fun t => me ⟨j,t⟩)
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
#print axioms mean_budget
end OrdinaryWildThreeHalves.Calibration.Endpoints
