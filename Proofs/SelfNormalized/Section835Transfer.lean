import Wild42Support
import SelfNormalized.Section835Actual
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {P : ProbabilityMeasure (Fin p → ℝ)} {κ M η c : ℝ}
variable {F : Matrix (Fin p) (Fin p) ℝ}

theorem actual_mills (bt : 1 ≤ B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ (ν : ProbabilityMeasure ℝ), boundedWeights ν B →
      ∀ n : ℕ, ScalarMills (Base.sample ν n) δ C := by
  obtain ⟨b,c,bp,cn,ineq⟩ := bounded_design_mills_ordinary bt
  exact ⟨b,c,bp,cn,fun ν wt n => ineq ν wt n⟩

def gaussL (K η c : ℝ) :=
  cMass (exp (((2:ℝ)^K-1)*(-log η))/normalTailConstant) (gaussianSaddleCap η) c

def gaussA (η : ℝ) := cHeight (gaussianSaddleCap η)

theorem central_actual [NeZero n] [NeZero p]
    (data : dataClass P M κ K)
    (fac : ∀ i j,(∑ l,F i l*F j l)=WildCountSupport.Specification.correl P i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lower : η ≤ gaussianMaxCDF F s) (upper : gaussianMaxCDF F s ≤ 1-η)
    (low : s-t ≤ c/√(logSize 1 p)) (ts : t ≤ s) :
    CentralBound p t (logSize n p) (gaussL K η c) (gaussA η) := by
  have gt := gaussian_moving_saddle_cap (n:=1) P F data fac ep eu upper
  have le : logSize 1 p ≤ logSize n p := by
    unfold logSize
    rw [Nat.cast_one,log_one];linarith only [Real.log_natCast_nonneg n]
  have vp : 1 ≤ √(logSize 1 p) := by simpa using sqrt_le_sqrt (logSize_ge_one 1 p)
  exact lower_central (logSize_ge_one n p) vp (sqrt_le_sqrt le) (sqrt_nonneg _) cn
    (div_nonneg (exp_nonneg _) normalTailConstant_pos.le) low ts gt
    (fun u hu => central_exponential_price P F data fac kp ep
      (lower.trans (maxcdf_monotone F hu)))

def gramBad (P : ProbabilityMeasure (Fin p → ℝ)) (j : Fin p) (H : ℝ) :
    Set (Rows n p) := {x | ∃ h : Fin 3,
      1/32 ≤ |blockAverage univ (fun y => affineFeature H h (y j)) x -
        ∫ y, affineFeature H h (y j) ∂(P:Measure (Fin p → ℝ))|}

def obsDecay (H : ℝ) := ((1:ℝ)/32)^2/(16*(H^2)^2)
def fitDecayRate (B H : ℝ) := ((1:ℝ)/16)^2/(4*((B^2+1)*H^2)^2)

theorem gramBad_prob [NeZero n] (P : ProbabilityMeasure (Fin p → ℝ)) (j : Fin p)
    (ho : 1 ≤ H) :
    (Base.sample P n).real (gramBad P j H) ≤ 6*exp (-(n:ℝ)*obsDecay H) := by
  unfold gramBad
  rw [Set.setOf_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  let a := 2*exp (-(n:ℝ)*(1/32:ℝ)^2/(16*(H^2)^2))
  have each(h:Fin 3):_≤a:=bounded_iid_average_tail (n:=n) P (fun y=>affineFeature H h (y j))
    ((affineFeature_measurable H h).comp (measurable_pi_apply _)) (sq_pos_of_pos (zero_lt_one.trans_le ho))
    (fun y=>affineFeature_cap ho h _) (by norm_num:0<(1:ℝ)/32) (by nlinarith only [ho,sq_nonneg (H-1)])
  apply (sum_le_sum (s:=univ) fun h _=>each h).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold a obsDecay
  push_cast
  ring_nf

theorem gramBad_good [NeZero n] (data : dataClass P M κ K) (ho : 1 ≤ H)
    (small : M/H^2 ≤ 1/32) (j : Fin p) (x : Rows n p) (good : x ∉ gramBad P j H) :
    coreOK (fun i => x i j) H := by
  let m := fun h : Fin 3 => blockAverage univ (fun y => affineFeature H h (y j)) x
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dev (h : Fin 3) : |m h-(∫ y,(y j)^h.val ∂(P:Measure (Fin p → ℝ)))| ≤ 1/16 := by
    let z := ∫ y,affineFeature H h (y j) ∂(P:Measure (Fin p → ℝ))
    have one : |m h-z| < 1/32 := lt_of_not_ge fun b => good ⟨h,b⟩
    have two := affineFeature_bias P j h ho (data.1 j).2.2.1 (data.1 j).2.2.2
    exact (abs_sub_le _ z _).trans ((add_le_add one.le (two.trans small)).trans_eq (by norm_num))
  have h0 := dev 0
  have h1 := dev 1
  have h2 := dev 2
  norm_num [integral_const] at h0
  norm_num [(data.1 j).1] at h1
  norm_num [(data.1 j).2.1] at h2
  let I := core (fun i => x i j) H
  have id (h : Fin 3) : (n:ℝ)*m h = ∑ i ∈ I,(x i j)^h.val := by
    dsimp only [m,blockAverage,affineFeature,I,core]
    simp only [Finset.sum_filter]
    field_simp
  have e0 := id 0
  have e1 := id 1
  have e2 := id 2
  norm_num at e0 e1 e2
  change (n:ℝ)*7/8 ≤ (I.card:ℝ) ∧ |∑ i ∈ I, x i j| ≤ (n:ℝ)/16 ∧
    (n:ℝ)*7/8 ≤ ∑ i ∈ I,(x i j)^2
  rw [←e0,←e1,←e2,abs_mul,abs_of_pos np]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [np,mul_le_mul_of_nonneg_left (abs_le.mp h0).1 np.le]
  · nlinarith only [mul_le_mul_of_nonneg_left h1 np.le]
  · nlinarith only [np,mul_le_mul_of_nonneg_left (abs_le.mp h2).1 np.le]

theorem coreData_price [NeZero n] [NeZero p] (data : dataClass P M κ K) (ho : 1 ≤ H)
    (small : M/H^2 ≤ 1/32) (reg : rate n p ≤ obsDecay H) :
    (Base.sample P n).real {x | ¬coreData x H} ≤ 6*(logSize n p ^3 / n) := by
  have inc : {x | ¬coreData x H} ⊆ ⋃ j, gramBad (n:=n) P j H := by
    intro x hx
    by_contra bad
    exact hx fun j => gramBad_good data ho small j x (fun t => bad (Set.mem_iUnion.mpr ⟨j,t⟩))
  refine (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (sum_le_sum (fun j _ => gramBad_prob (n:=n) P j ho)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←rate_squared]
  linarith only [exp_gram_union_budget reg]

theorem fitPrice_small [NeZero n] [NeZero p] (reg : rate n p ≤ fitDecayRate B H) :
    (p:ℝ)*(5*gramPrice n B H) ≤ 10*(logSize n p^3/n) := by
  have u := exp_gram_union_budget reg
  rw [←rate_squared]
  unfold gramPrice
  unfold fitDecayRate at u
  rw [←mul_div_assoc] at u
  linarith only [u]
#print axioms actual_mills
#print axioms central_actual
#print axioms coreData_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
