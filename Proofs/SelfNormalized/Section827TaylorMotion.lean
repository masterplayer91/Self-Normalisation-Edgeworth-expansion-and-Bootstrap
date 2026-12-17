import SelfNormalized.Section827TaylorFit
import SelfNormalized.Section827TaylorProfile
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {J:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}

variable [NeZero n] [NeZero p]
variable {ν:ProbabilityMeasure ℝ} {η c K B U C r V:ℝ}

theorem JetLip.move (lip:JetLip w χ η c V x)
    (design:EvenDesign w χ η c K H B U C x)
    (kn:0≤K) (cp:0<c) (vn:0≤V) (hr:|r|≤5)
    {v u:ℝ×ℝ} (hv:v∈jetArea p η) (hu:u∈jetArea p η):
    |jetAdjustment (jetBand w χ x v) r x-jetAdjustment (jetBand w χ x u) r x|≤
      jetSlope p K c V*√(sixthWidth x)*‖v-u‖:=
  jet_adjust_lip kn design.size design.damp cp vn (lip.1 v hv) (lip.1 u hu) hr
    (norm_nonneg _) (lip.2 v hv u hu)

omit [NeZero p] in
theorem jet_in_area (ep:0<η) {t:ℝ} (ht:t∈Icc η (1-η)):
    (t,0)∈jetArea p η:=by
  have n:0≤η/(16*p):=by positivity
  exact ⟨ht,neg_nonpos.mpr n,n⟩

theorem jet_step (x:Rows n p):
    √(sixthWidth x)*(1/(n:ℝ)^2)≤sixthWidth x:=by
  have one:(1:ℝ)≤n:=by exact_mod_cast NeZero.one_le
  have h:1/(n:ℝ)^2≤1:=one_div_le_one_div_of_le (by norm_num: (0:ℝ)<1)
    (one_le_pow₀ one) |>.trans (by norm_num)
  have ge:1/(n:ℝ)^2≤sixthWidth x:=by
    unfold sixthWidth
    apply le_add_of_nonneg_right
    positivity
  have ls:1/(n:ℝ)^2≤√(sixthWidth x):=by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact (mul_le_of_le_one_right (by positivity) h).trans ge
  exact (mul_le_mul_of_nonneg_left ls (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (sixthWidth_pos x).le)

theorem JetLip.shift (lip:JetLip w χ η c V x)
    (design:EvenDesign w χ η c K H B U C x)
    (ep:0<η) (kn:0≤K) (cp:0<c) (vp:0<V) (hr:|r|≤5)
    (le:1/(n:ℝ)^2≤η/(16*p)) {t d:ℝ} (ht:t∈Icc η (1-η)) (hd:|d|≤1/(n:ℝ)^2):
    |jetAdjustment (jetBand w χ x (t,d)) r x-jetAdjustment (jetBand w χ x (t,0)) r x|≤
      jetSlope p K c V*sixthWidth x:=by
  have hv:(t,d)∈jetArea p η:=⟨ht,abs_le.mp (hd.trans le)⟩
  have mov:=lip.move design kn cp vp.le hr hv (jet_in_area ep ht)
  have e:‖(t,d)-(t,(0:ℝ))‖=|d|:=by simp [Prod.norm_def]
  rw [e,mul_assoc] at mov
  exact mov.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)).trans (jet_step x))
    (jetSlope_pos p kn cp vp).le)

end SelfNormalized.TwoRunBounds
end
