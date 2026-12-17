import SelfNormalized.Section821Marks
import SelfNormalized.Section821Central
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

def Costs (n:ℕ) (P:ProbabilityMeasure (Vec p)) (s:ℝ)
    (w:Rows m p→ℝ) (d:ℝ):Prop:=
    Charge (sample P m) w d ∧
    ∀j:Fin p,Charge (tiltedRows P m (s/√n) (1*√n/√(logSize n p)) j) w d

theorem Costs.add {d e:ℝ} {v w:Rows m p→ℝ} (cv:Costs n P s v d) (cw:Costs n P s w e):
    Costs n P s (fun x=>v x+w x) (d+e):=
  ⟨cv.1.add cw.1,fun j=>(cv.2 j).add (cw.2 j)⟩

theorem Costs.pad_bound [NeZero n] [NeZero p] {w:Rows m p→ℝ} {d Y K:ℝ}
    (cw:Costs n P s w d) (yn:0≤Y) (gu:γ<1)
    (cs:Costs n P s (fun x:Rows m p=>(shift n f x)^2) (K*((logSize 1 p)^2/n))):
    Costs n P s (pad n Y γ u s f w) (1/rootDim p*d+overhead n p s Y γ u K):=by
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have pn:=root_pos p
  have wn:0≤weight Y γ u:=by linarith only [weight_ge (u:=u) yn gu]
  have mp:0≤mesh n p Y γ u:=by unfold mesh;positivity
  have z {μ:Measure (Rows m p)} [IsProbabilityMeasure μ]
      (h:Charge μ w d) (v:Charge μ (fun x=>(shift n f x)^2) (K*((logSize 1 p)^2/n))):
      Charge μ (pad n Y γ u s f w) (1/rootDim p*d+overhead n p s Y γ u K):=by
    unfold overhead
    rw [←add_assoc]
    exact ((h.mul (one_div_pos.mpr pn).le).add (v.mul (show 0≤1+|s| by positivity))).shift mp
  refine ⟨z cw.1 cs.1,fun j=>?_⟩
  haveI:=tilted_probability P m (s/√n) (1*√n/√(logSize n p)) j (by positivity)
  exact z (cw.2 j) (cs.2 j)

theorem cost_total [NeZero p] {r d c z T:ℝ} (cn:0≤c) (dn:0≤d) (tp:0≤T)
    (zn:0≤z) (zz:rootDim p*z≤T*r^2):
    c*((1+sqrt (2*log p)) *((1/rootDim p*d+z)+(1/rootDim p*d+z))+r^2)≤
      c*(7+6*T)*(d+r^2):=by
  have pn:=root_pos p
  generalize hx:rootDim p=x at pn zz ⊢
  have q:=root_comparison p
  rw [hx] at q
  rw [mul_assoc c (7+6*T)]
  apply mul_le_mul_of_nonneg_left _ cn
  apply le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right q (show 0≤(1/x*d+z)+(1/x*d+z) by positivity)) (r^2))
  have eq:x*(1/x*d)=d:=by field_simp
  linarith only [eq,zz,dn,mul_nonneg dn tp,sq_nonneg r]

end OrdinaryWildThreeHalves.EvenFit.Moving
