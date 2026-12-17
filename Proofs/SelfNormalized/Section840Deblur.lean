import SelfNormalized.Section840Band
import SelfNormalized.Section840SignedTarget
import SelfNormalized.Section839PopulationDensity
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open Motion Section811
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}


theorem deblur (Z:Vec p→Vec k) (zm:Measurable Z) {v:ℝ≥0} (vp:v≠0)
    {s t d:ℝ} (dn:0≤d) (td:|t-s|≤d) (f:Vec p→ℝ) (fm:Measurable f)
    (fi:Integrable f (fitStd p)):
    |(∫y in orthant (flatCut t),smDens (fitStd p) f Z v y) -
      ∫w in {w|∀j,s≤Z w j}, f w ∂fitStd p|≤
    (∫w in band Z s d, |f w| ∂fitStd p)+noiseCost k v d*(∫w,|f w| ∂fitStd p):=by
  classical
  let E:Set (Vec p):={w|∀j,s≤Z w j}
  have em:MeasurableSet E:=zm (orthant_measurable (flatCut s))
  let B:=band Z s d
  have bm:=band_meas Z zm s d
  let K:=kernel Z v t
  have ki:Integrable (fun w=>f w*K w) (fitStd p):=by
    apply fi.norm.mono' (fm.mul (kernel_meas Z zm v t)).aestronglyMeasurable
    refine ae_of_all _ fun w=>?_
    obtain ⟨nn,ub⟩:=kernel_bound Z v t w
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,abs_of_nonneg nn]
    exact mul_le_of_le_one_right (abs_nonneg _) ub
  let a:=noiseCost k v d
  have nn:0≤a:=by unfold a noiseCost;positivity
  let M:=fun w=> B.indicator (fun u=>|f u|) w + a*|f w|
  have mi:Integrable M (fitStd p):=(fi.abs.indicator bm).add (fi.abs.const_mul _)
  have pt(w):‖f w*K w - E.indicator f w‖≤M w:=by
    let e:=E.indicator (fun _=> (1:ℝ)) w
    have eq: E.indicator f w=f w*e:=by
      by_cases c:w∈E <;> simp [e,c]
    rw [eq,←mul_sub,Real.norm_eq_abs,abs_mul]
    unfold M
    by_cases wb:w∈B
    · have h:|K w-e|≤1:=by
        obtain ⟨lo,hi⟩:=kernel_bound Z v t w
        unfold e K
        by_cases c:w∈E
        · rw [Set.indicator_of_mem c];exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [Set.indicator_of_not_mem c];exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [Set.indicator_of_mem wb]
      exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · rw [Set.indicator_of_not_mem wb,zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right (band_outside Z vp dn td w wb) (abs_nonneg _)
  rw [smooth_set_eq _ _ fm fi _ zm vp (orthant_measurable _),←integral_indicator em]
  change |(∫w,f w*K w ∂fitStd p)-(∫w,E.indicator f w ∂fitStd p)| ≤ _
  rw [←integral_sub ki (fi.indicator em),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le mi (ae_of_all _ pt)).trans_eq ?_
  unfold M
  rw [integral_add (fi.abs.indicator bm) (fi.abs.const_mul _),integral_indicator bm,integral_const_mul]

theorem absolute_mass {f:Vec p→ℝ} (fm:Measurable f) (fi:Integrable f (fitStd p))
    {E:Set (Vec p)} (em:MeasurableSet E) {R:ℝ} (h:∀S:Set (Vec p), S⊆E →
      |∫w in S,f w ∂fitStd p|≤R):
    (∫w in E,|f w| ∂fitStd p)≤2*R:=by
  let A:={w|0≤f w}
  have am:MeasurableSet A:=measurableSet_le measurable_const fm
  have su:E∩A⊆E:=Set.inter_subset_left
  have nu:E\A⊆E:=Set.diff_subset
  have d:Disjoint (E∩A) (E\A):=Set.disjoint_left.mpr fun _ e b=>b.2 e.2
  have he:(E∩A)∪(E\A)=E:=by ext; simp
  have pos:(∫w in E∩A,|f w| ∂fitStd p)=∫w in E∩A,f w ∂fitStd p:=by
    exact setIntegral_congr_fun (em.inter am) fun w hw=>abs_of_nonneg hw.2
  have neg:(∫w in E\A,|f w| ∂fitStd p)=-(∫w in E\A,f w ∂fitStd p):=by
    rw [←integral_neg]
    exact setIntegral_congr_fun (em.diff am) fun w hw=>abs_of_neg (lt_of_not_ge hw.2)
  conv_lhs => rw [←he,setIntegral_union d (em.diff am) fi.abs.integrableOn fi.abs.integrableOn,pos,neg]
  linarith only [(abs_le.mp (h _ su)).2,(abs_le.mp (h _ nu)).1]

end OrdinaryWildThreeHalves.EvenFit.Signed
