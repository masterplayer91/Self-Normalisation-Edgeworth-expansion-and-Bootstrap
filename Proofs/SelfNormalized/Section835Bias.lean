import SelfNormalized.Section835Samples
import SelfNormalized.Section835Center
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {M : ℝ} {x : Rows n p}
def colRisk (D : ℝ) (x : Rows n p) (j : Fin p) :=
  D^3/n + D^3/(n:ℝ)^2*rowFourth x j
def baseBias (M : ℝ) := 2*(100*(M+2)+80000)

theorem orig_bias [NeZero n] (mn : 0 ≤ M) (dp : 0 < D) (dn : D ≤ n)
    (good : x ∉ originalBad M D) (j : Fin p) :
    D^2*(scatterMean x j-1)^2 ≤ baseBias M*colRisk D x j := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have h : (rawTotal x j)^2 ≤ 100*D*(1+n*1+rawEnergy x j) :=
    le_of_not_gt (fun b => good (Set.mem_iUnion.mpr ⟨j,Or.inl b⟩))
  have q : (∑ i, ((x i j)^2-1))^2 ≤
      100*D*(1+n*M+∑ i,((x i j)^2-1)^2) :=
    le_of_not_gt (fun b => good (Set.mem_iUnion.mpr ⟨j,Or.inr b⟩))
  have nn : 0 ≤ rawEnergy x j := sum_nonneg (fun _ _ => sq_nonneg _)
  have ra : 0 ≤ rowFourth x j := sum_nonneg (fun _ _ => by positivity)
  have sh : (rawTotal x j)^2 ≤ 200*D*(n+rawEnergy x j) := by
    linarith only [h,mul_le_mul_of_nonneg_right no dp.le,mul_nonneg dp.le nn]
  have sm := small_mean dp np dn sh (energy_cs x j)
  have v : (∑ i,((x i j)^2-1)^2) ≤ rowFourth x j+n := by
    have y := sum_le_sum (s:=univ) (fun i _ => show ((x i j)^2-1)^2 ≤ (x i j)^4+1 by
      nlinarith only [sq_nonneg (x i j)])
    rwa [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at y
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at q
  have en : (rawEnergy x j-n)^2 ≤ 100*D*((M+2)*(n+rowFourth x j)) := by
    refine q.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [v,no,mul_nonneg mn ra,ra]
  refine (bias_bound (D:=D) x j en sm).trans_eq ?_
  unfold colRisk baseBias
  field_simp
  <;> ring

def nextBias (B c : ℝ) := 2*c+72*(1+scatterCoeff B)

theorem price_bias {y : Rows n p} (dn : 0 ≤ D) (j : Fin p)
    (h : D^2*(scatterMean y j-1)^2 ≤ C*colRisk D x j) :
    scatterRisk x y D B j ≤ nextBias B C*colRisk D x j := by
  have ra : 0 ≤ rowFourth x j := sum_nonneg (fun _ _ => by positivity)
  have bn : 0 ≤ scatterCoeff B := by unfold scatterCoeff; positivity
  unfold nextBias scatterRisk
  unfold colRisk at h ⊢
  linarith only [h,show 0 ≤ scatterCoeff B*(D^3/n) by positivity,
    show 0 ≤ D^3/(n:ℝ)^2*rowFourth x j by positivity]
#print axioms orig_bias
end OrdinaryWildThreeHalves.Calibration.Endpoints
