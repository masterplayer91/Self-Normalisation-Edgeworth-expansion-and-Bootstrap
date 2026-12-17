import SelfNormalized.Section838Cubic
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
open EvenFit.One.Trilinear (unit tensor)
def pick (v:ℝ) := if 0≤v then (1:ℝ) else -1
theorem pick_abs (v:ℝ) : |pick v|≤1:=by unfold pick;split <;> norm_num
theorem pick_id (v:ℝ): v*pick v=|v|:=by
  unfold pick; split_ifs with h
  · rw [mul_one,abs_of_nonneg h]
  · rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]

def pol (i j l:Fin p) : (Vec p→ℝ) →ₗ[ℝ] ℝ where
  toFun f := EvenFit.One.Trilinear.coeff f i j l
  map_add' f g := by simp only [EvenFit.One.Trilinear.coeff,Pi.add_apply];ring
  map_smul' c f := by simp only [EvenFit.One.Trilinear.coeff,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def contract (σ:Fin p→Fin p→Fin p→ℝ) : (Vec p→ℝ) →ₗ[ℝ] ℝ :=
  ∑ i,∑ j,∑ l, σ i j l • pol i j l
theorem contract_apply (σ:Fin p→Fin p→Fin p→ℝ) (f:Vec p→ℝ) :
    contract σ f = ∑i,∑j,∑l, EvenFit.One.Trilinear.coeff f i j l * σ i j l := by
  simp only [contract,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _=> sum_congr rfl fun j _=>sum_congr rfl fun l _=>mul_comm _ _

theorem contract_mono (σ:Fin p→Fin p→Fin p→ℝ) (hσ:∀i j l, |σ i j l|≤1) (a b c:Fin p) :
    |contract σ (fun u=>u a*u b*u c)| ≤ 1 := by
  have e(i j l:Fin p):EvenFit.One.Trilinear.coeff (fun u : Vec p=>u a*u b*u c) i j l=
      (unit i a*unit j b*unit l c+unit i a*unit j c*unit l b+
       unit i b*unit j a*unit l c+unit i b*unit j c*unit l a+
       unit i c*unit j a*unit l b+unit i c*unit j b*unit l a)/6:=by
    simp only [EvenFit.One.Trilinear.coeff,Pi.add_apply,Pi.sub_apply,Pi.neg_apply];ring
  rw [contract_apply]
  simp only [e,div_mul_eq_mul_div,←sum_div,add_mul,sum_add_distrib]
  have h(i j l:Fin p):(∑x,∑y,∑z,unit x i * unit y j * unit z l*σ x y z)=σ i j l:=by
    simp [unit,ite_mul,mul_ite,sum_ite_irrel]
  simp only [h]
  have bounds:=fun i j l=>abs_le.mp (hσ i j l)
  have ha:=bounds a b c
  have hb:=bounds a c b
  have hc:=bounds b a c
  have hd:=bounds b c a
  have he:=bounds c a b
  have hf:=bounds c b a
  apply abs_le.mpr; constructor <;> linarith

theorem contract_row (σ:Fin p→Fin p→Fin p→ℝ) (n:ℕ) (P:ProbabilityMeasure (Vec p))
    (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) :
    contract σ (rowFunction n P F s) =
    affinePartial (fun J=>contract σ (rowTerm P F s J)) (truncOrder (rate n p)) := by
  have eq : rowFunction n P F s =
      ∑i∈range (truncOrder (rate n p)), ((-1:ℝ)^i) •
        ∑J∈(univ:Finset (Fin p)).powersetCard i,rowTerm P F s J := by
    funext u
    simp only [rowFunction,affinePartial,affineLayer,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq]
  simp only [map_sum,map_smul,smul_eq_mul,affinePartial,affineLayer]

theorem sum_uniform {R:ℝ} {f:Fin k→ℝ} (h:∀i,|f i|≤R):
    |∑i,f i|≤k*R:=by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _=>h i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem contract_tensor (σ:Fin p→Fin p→Fin p→ℝ) (hσ:∀i j l, |σ i j l|≤1)
    (j:Fin k→Fin p) {T:Fin k→Fin k→Fin k→ℝ} {R:ℝ} (hT:∀i j l, |T i j l|≤R) :
    |contract σ (fun u=>∑a,∑b,∑c,T a b c*(u (j a)*u (j b)*u (j c)))| ≤
      k*(k*(k*R)) := by
  have eq : (fun u : Vec p=>∑a,∑b,∑c,T a b c*(u (j a)*u (j b)*u (j c))) =
      ∑a,∑b,∑c,T a b c • (fun u:Vec p=>u (j a)*u (j b)*u (j c)) := by
    funext u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply sum_uniform;intro a
  apply sum_uniform;intro b
  apply sum_uniform;intro c
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (contract_mono σ hσ _ _ _)).trans (hT a b c)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
