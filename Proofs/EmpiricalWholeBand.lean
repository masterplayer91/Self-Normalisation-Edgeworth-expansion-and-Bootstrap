import EmpiricalComponentInheritance
import EmpiricalAtomRate
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments TrueBoundedComponent EmpiricalTwoBands EmpiricalFrequency PolynomialBandShift PolynomialJitter
variable {n p k d:ℕ}[NeZero n]

private theorem full_kept (M:Fin n→ℝ)(m0:∀i,0≤M i)(mw:markFrac M<1)
    (f:Fin n→ℂ)(uf:∀i,‖f i‖≤1):
    ‖average f id‖≤‖cutAvg M f‖+markFrac M:=by
  let w:=markFrac M
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have w0:0≤w:=mul_nonneg (inv_nonneg.mpr np.le) (sum_nonneg (fun i _=>m0 i))
  have cm:((1-w:ℝ):ℂ)≠0:=by exact_mod_cast (sub_pos.mpr mw).ne'
  let S:=average (fun i=>(M i:ℂ)*f i) id
  have eq:average f id=((1-w:ℝ):ℂ)*cutAvg M f+S:=by
    unfold cutAvg
    change _=((1-w:ℝ):ℂ)*(_ / ((1-w:ℝ):ℂ))+S
    rw [mul_comm ((1-w:ℝ):ℂ) _,div_mul_cancel₀ _ cm]
    unfold S EmpiricalFrequency.average;simp only [id_eq,←mul_add,←sum_add_distrib]
    congr 1;apply sum_congr rfl;intro i _;ring
  have tail:‖S‖≤w:=by
    change ‖(n:ℂ)⁻¹*∑i,(M i:ℂ)*f i‖≤_
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr np.le)
    apply (norm_sum_le _ _).trans
    apply sum_le_sum;intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (m0 i)]
    exact mul_le_of_le_one_right (m0 i) (uf i)
  rw [eq]
  apply (norm_add_le ..).trans
  apply add_le_add _ tail
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr mw.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

def centerShift (x:Rows n p):V p:=fun j=> -(∑i,x i j)/(n:ℝ)

def translateFit (x:Rows n p)(m:V p):Measure (V p):=(indexLaw n).map (fun i=>x i+m)

theorem whole_band_shift (F:Frame p k d)(x:Rows n p){K W a R ρ e:ℝ}
    (good:goodSample F K W a R ρ e x)(small:e≤1)(m:V p)(shift:‖m‖≤W)
    (t:V k)(ht:t∈band a R):‖cf F (translateFit x m) t‖≤ρ+e:=by
  let f:=fun i=>phase F t (x i+m)
  let M:=fun i=>flag K (x i)
  have m0(i):0≤M i:=by unfold M flag;split<;>norm_num
  have high:=full_kept M m0 (good.1.trans_le small) f (fun i=>(phase_unit F t _).le)
  unfold cf translateFit
  rw [integral_map (measurable_of_finite _).aemeasurable (cont_phase ..).measurable.aestronglyMeasurable,integral_index]
  exact high.trans (add_le_add (good.2 _ shift t ht).le good.1.le)

theorem whole_band (F:Frame p k d)(x:Rows n p){K W a R ρ e:ℝ}
    (good:goodSample F K W a R ρ e x)(small:e≤1)(shift:‖centerShift x‖≤W)
    (t:V k)(ht:t∈band a R):‖cf F (fitted x) t‖≤ρ+e:=by
  have id:fitted x=translateFit x (centerShift x):=by
    unfold fitted translateFit
    congr 1;funext i j;dsimp [centered,centerShift];ring
  rw [id];exact whole_band_shift F x good small _ shift t ht

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.whole_band
