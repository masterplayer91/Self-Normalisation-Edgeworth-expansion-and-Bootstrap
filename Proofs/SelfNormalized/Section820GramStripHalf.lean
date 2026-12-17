import SelfNormalized.Section820GramTilt

/-! The first moment of the weighted Gram deviation under both crossing
tilts, evaluated on a group of h rows of a balanced sample split. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2200000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)


open SelfNormalized.Specification (projectedGap)
open SelfNormalized.Experiments (maximum)
variable {h l:ℕ} {P:ProbabilityMeasure (Vec p)}
    {η s u γ:ℝ} {A:Matrix (Fin p) (Fin p) ℝ}

def gramAbs (P:ProbabilityMeasure (Vec p)) (H:Table p) (x:Rows h p) :=
  ∑i,∑j,|H i j| * |gramDiff P x i j|

def gramMass (H:Table p) := ∑i,∑j,|H i j|
def gramUnit (n:ℕ) (H:Table p) := √(logSize 1 p)/√n * gramMass H

def gramTiltRoot (M η:ℝ) :=
  let S:=gaussianSaddleCap (η/2)
  √(varC M S S)

theorem gram_mass_nn (H:Table p) : 0 ≤ gramMass H :=
  sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _

theorem gram_unit_nn (n:ℕ) (H:Table p) : 0 ≤ gramUnit n H :=
  mul_nonneg (by positivity) (gram_mass_nn H)

theorem gram_abs_nn (P:ProbabilityMeasure (Vec p)) (H:Table p) (x:Rows h p) :
    0≤gramAbs P H x:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>
      mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem gram_abs_meas (P:ProbabilityMeasure (Vec p)) (H:Table p) :
    Measurable (gramAbs (h:=h) P H) := by
  unfold gramAbs
  simp only [gramDiff,raw,Pi.sub_apply,id_eq];fun_prop

theorem gram_charge_root {α:Type*} [MeasurableSpace α] {μ:Measure α}
    [IsProbabilityMeasure μ] {f:α→ℝ} {a b:ℝ} (fm:Measurable f) (fn:∀x,0≤f x)
    (q:Charge μ (fun x=>f x^2) a) (bn:0≤b) (le:a≤b^2):
    Charge μ f b:=by
  have hi:MemLp f 2 μ:=(memLp_two_iff_integrable_sq fm.aestronglyMeasurable).mpr q.int
  have v:=ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_def' hi] at v
  have e:(∫x,f x ∂μ)^2 ≤ ∫x,(f x)^2 ∂μ:=sub_nonneg.mp v
  exact ⟨fm,fn,hi.integrable one_le_two,
    (sq_le_sq₀ (integral_nonneg fn) bn).mp (e.trans (q.est.trans le))⟩

theorem gram_tilt_first [NeZero h] [NeZero n] [NeZero p] (bal:n≤3*h)
    (data:dataClass P M κ U) (mn:0≤M) (H:Table p)
    {hi a S:ℝ} (hp:0≤hi) (acap:|a| *hi≤S) (cap:|a|≤S*√(logSize 1 p)/√n) (j:Fin p):
    Charge (tiltedRows P h a hi j) (gramAbs P H)
      (√(varC M S S) * gramUnit n H) := by
  haveI := tilted_probability P h a hi j hp
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dn:=zero_le_one.trans (logSize_ge_one 1 p)
  have g:=gram_abs_tilt (n:=h) data H hp acap j
  refine gram_charge_root (gram_abs_meas ..) (gram_abs_nn P H) g
    (mul_nonneg (sqrt_nonneg _) (gram_unit_nn ..)) ?_
  have vn:0≤varC M S S:=by unfold varC; positivity
  unfold gramUnit gramMass
  rw [mul_pow,sq_sqrt vn,mul_pow,div_pow,sq_sqrt dn,sq_sqrt np.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (var_le bal mn (logSize_ge_one 1 p) cap) (sq_nonneg _)

theorem gram_half_estimate [NeZero p] [NeZero h] [NeZero n] (bal:n≤3*h)
    (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (central:curve A s∈Icc η (1-η)) (mn:0≤M) (H:Table p):
    let D:=logSize n p
    let b:=gramTiltRoot M η * gramUnit n H
    Charge (sample P h) (gramAbs P H) b ∧
    ∀j:Fin p,Charge (tiltedRows P h (s/√n) (1*√n/√D) j) (gramAbs P H) b:=by
  intro D b
  have hp:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one _ _)
  let S:=gaussianSaddleCap (η/2)
  have sn:0≤S:=sqrt_nonneg _
  constructor
  · have q:=gram_tilt_first bal data mn H (hi:=0) (a:=0) (S:=S)
      le_rfl (by simpa using sn) (by rw [abs_zero];positivity) (0:Fin p)
    simpa [tiltedRows] using q
  intro j
  have a:=Move.central_abs A ep central
  have l:|s|≤S*√(logSize 1 p):=gaussian_central_absolute P A data fac (by positivity:0<η/2)
    (by linarith:η/2<1) a
  have c1:|s/√n|≤S*√(logSize 1 p)/√n:=by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr hp)]
    exact div_le_div_of_nonneg_right l (by positivity)
  have c2:|s/√n| *(1*√n/√D)≤S:=by
    have ld:logSize 1 p≤D:=by
      simp only [D,logSize,Nat.cast_one,log_one,add_zero]
      linarith only [log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)]
    have c3:=c1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ld) sn) (sqrt_nonneg _))
    apply (mul_le_mul_of_nonneg_right c3 (by positivity:0≤1*√n/√D)).trans_eq
    field_simp
  exact gram_tilt_first bal data mn H (by positivity) c2 c1 j

theorem split_gram_abs [NeZero h] [NeZero l] (P:ProbabilityMeasure (Vec p))
    (H:Table p) (x:Rows (h+l) p):
    gramAbs P H x ≤ gramAbs P H (halves h l x).1 + gramAbs P H (halves h l x).2 := by
  unfold gramAbs
  rw [←sum_add_distrib]
  apply sum_le_sum; intro i _
  rw [←sum_add_distrib]
  apply sum_le_sum; intro j _
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,add_sq,sq_abs,sq_abs]
  refine le_trans (b:=(gramDiff P (halves h l x).1 i j)^2+
    (gramDiff P (halves h l x).2 i j)^2) ?_ (add_le_add_right (le_add_of_nonneg_right (by positivity)) _)
  simp only [gramDiff,raw,Pi.sub_apply,id_eq,Nat.cast_add]
  exact split_average (h:=h) (l:=l) (fun r=>x r i*x r j) (pop id P i j)

theorem neg_gram_abs (P:ProbabilityMeasure (Vec p)) (H:Table p) (x:Rows n p) :
    gramAbs (law (negs p) P) H (rows (negs p) x) = gramAbs P H x := by
  have eq : pop id (law (negs p) P)=pop id P :=funext fun i=>funext fun j=>neg_corr P i j
  simp only [gramAbs,gramDiff,eq,Pi.sub_apply,raw,rows,reflect,negs,pm,Bool.false_eq_true,
    if_false,neg_one_mul,neg_mul_neg]

end OrdinaryWildThreeHalves.EvenFit
end
