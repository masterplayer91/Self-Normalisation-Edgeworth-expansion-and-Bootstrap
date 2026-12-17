import SelfNormalized.Section818ScatterBand
import SelfNormalized.Section818ScatterColumn
import SelfNormalized.Section818ScatterFail
import SelfNormalized.Section818ScatterMG
import SelfNormalized.Section818SingletonDef
import SelfNormalized.Section818ShellResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

def scale (L:ℝ):=1+L+L^2
def pen (A B L c:ℝ):=
    4*exp (L^2*A) + shellK * exp (cost A B (scale L)) *
       stripSize (slope c (realBound A B (scale L)))

theorem pen_nonneg (A B L:ℝ) (cp:0<c) : 0≤pen A B L c :=by
  have h:=shellK_nonneg
  have f:=stripSize_pos (slope_positive cp (realBound A B (scale L)))
  unfold pen;positivity

theorem low_design {d:Vec n} (dn:1≤D) (tn:0≤t) (tu:t≤L*√D)
    (h:Design D A d) (q:(∑i,d i^2)≤1/2):
    1 ≤ 4*exp (L^2*A)*(exp (-t^2/2)*(1+t)*bill D d):=by
  have dp:=zero_lt_one.trans_le dn
  have dd:D/2≤A:=by linarith only [q,(abs_le.mp h.center).1,
    (le_div_iff₀ dp).mp (show (1:ℝ)/2≤A/D by linarith only [q,(abs_le.mp h.center).1])]
  have b:(1:ℝ)/4≤bill D d:=by
    unfold bill
    nlinarith only [q,sq_nonneg ((∑i,d i^2)-1/2),show 0≤D*(∑i,d i^4) by positivity]
  have et:1≤exp (L^2*A)*exp (-t^2/2):=by
    rw [←exp_add,one_le_exp_iff]
    have u:=pow_le_pow_left₀ tn tu 2
    rw [mul_pow,sq_sqrt dp.le] at u
    linarith only [u,mul_le_mul_of_nonneg_left dd (sq_nonneg L)]
  have q₁:=(one_le_mul_of_one_le_of_one_le et (le_add_of_nonneg_right tn))
  have q₂:=(one_le_mul_of_one_le_of_one_le q₁ (by linarith only [b]:1≤4*bill D d))
  exact q₂.trans_eq (by ring)

theorem bill_positive {d:Vec n} (dn:1≤D) (q:(1:ℝ)/2≤∑i,d i^2):
    0<bill D d:=by
  have pos:0<∑i,d i^4:=by
    by_contra! bd
    have h:=sum_four d
    nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) bd,q]
  have dp:=zero_lt_one.trans_le dn
  unfold bill;positivity

theorem shift_cap (dn:1≤D) (ln:0≤L) (tn:0≤t) (tu:t≤L*√D) (sp:0<σ)
    (hr:r=t^2+1/σ ∨ r= -(t^2+1/σ)):
    |t| ≤ scale L * √D ∧ |r|≤scale L*(D+1/σ):=by
  have dp:=zero_lt_one.trans_le dn
  have up:=pow_le_pow_left₀ tn tu 2
  rw [mul_pow,sq_sqrt dp.le] at up
  refine ⟨(abs_of_nonneg tn).le.trans (tu.trans
    (mul_le_mul_of_nonneg_right (by unfold scale;nlinarith) (sqrt_nonneg _))),?_⟩
  have eq:|r|=t^2+1/σ:=by rcases hr with rfl|rfl <;>simp only [abs_neg,abs_of_nonneg
    (show 0≤t^2+1/σ by positivity)]
  rw [eq,mul_add]
  exact add_le_add (up.trans (mul_le_mul_of_nonneg_right
    (by unfold scale;linarith) dp.le)) (le_mul_of_one_le_left (by positivity)
    (by unfold scale;nlinarith))

theorem Design.neg {d:Vec n} (a:Design D A d):Design D A (-d):=by
  exact ⟨by simpa using a.sq,by simpa using a.center,by simpa using a.cube,by simpa using a.cap⟩

theorem neg_bill (D:ℝ) (d:Vec n):bill D (-d)=bill D d:=by
  simp [bill,show ∀i,(-d i)^4=d i^4 from fun i=>by ring]

end Scatter

end OrdinaryWildThreeHalves.EvenFit
