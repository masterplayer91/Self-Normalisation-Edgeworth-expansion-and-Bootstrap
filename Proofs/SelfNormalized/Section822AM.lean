import SelfNormalized.Section822Sieve
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}

theorem tangent_hit (P:ProbabilityMeasure (Vec p)) (F:Table p) (a:ℝ) (x:Rows n p) (j:Fin p)
    (dn:0≤d) (ds:d≤s) (hit:s<Moving.linearTest P F a s x j)
    (dx:Moving.swing P F a x≤d/2) : s-d≤|column x j| := by
  let Q:=coordinateEmpiricalSquare j x
  let V:=(∑i,x i j)/√n
  have qn:0≤Q:=by unfold Q coordinateEmpiricalSquare;positivity
  have q:√Q≤(1+Q)/2:=by nlinarith only [sq_sqrt qn,sq_nonneg (√Q-1)]
  have z: (s-d)*√Q < |V|:=by
    change s< |V|-s/2*(Q-1)+Moving.swing P F a x at hit
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left q (sub_nonneg.mpr ds))
    linarith only [hit,dx,mul_nonneg dn qn]
  have qp:0<Q:=by
    by_contra! h
    have e:Q=0:=le_antisymm h qn
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    unfold Q coordinateEmpiricalSquare at e
    have t:=(div_eq_zero_iff.mp e).resolve_right np.ne'
    have v(i:Fin n):x i j=0:=by
      have w:=(sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg (x i j))).mp t i (mem_univ _)
      nlinarith
    have t0:V=0:=by simp [V,v]
    rw [t0,abs_zero] at z
    exact not_le.mpr z (mul_nonneg (sub_nonneg.mpr ds) (sqrt_nonneg _))
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have eq:column x j=V/√Q:=by
    unfold column V Q coordinateEmpiricalSquare
    rw [Real.sqrt_div (by positivity),div_div_div_cancel_right₀ (sqrt_pos.mpr np).ne']
  rw [eq,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (le_div_iff₀ (sqrt_pos.mpr qp)).mpr z.le

def height (n p:ℕ) (c:ℝ):=c*√(n:ℝ)/√(logSize n p)
theorem retained {x:Rows n p} {j:Fin p} (ok:x∉omittedColumn c j) (i:Fin n) :
    |x i j|≤height n p c:=retained_observation_bound (fun i=>x i j) ok i

end OrdinaryWildThreeHalves.EvenFit.Signed
