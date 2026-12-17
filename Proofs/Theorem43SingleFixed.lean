import Theorem43SingleSharpness
import PairedPrimitiveOrthants
import FittedCubeInclusion
import BoundedEmpiricalCubeEndpoint

/-!
# Single wild bootstrap for the maximum of absolute self-normalized sums

The statistic, centering, random denominator and conditional left quantile
are those of the single wild rule in SelfNormalized.Experiments.

Main results in SelfNormalized.WildEndpoint

* fixed_lift bounds the absolute coverage error by C(p)/n. The degree-two
  lift includes the mixed products of distinct coordinates.
* scalar_coverage uses the original projected gap.
* Independent.independent_coverage only requires a marginal projected gap
  for product laws, including different marginal distributions.
* conditional_envelope gives a pointwise bound uniform over a compact
  threshold interval, with expectation at most C(p)/n. This result allows
  arbitrary dependence and needs no gap assumption on the data.
* growing_window obtains a qualitative increasing dimension cutoff. It
  provides no explicit speed of growth.

The deterministic array estimate is WildCube.Product.conditional_cube.
The uniform exponential-dimension upper bound for general iid vectors
in WildCube.Theorem43Single is a separate proposition.
-/

/-! ## Logarithms of row transforms -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

theorem apply_log {m b z : ℂ} {L r : ℝ} (lp : 1 ≤ L) (rp : 0 ≤ r)
    (hb : ‖b‖ ≤ L*r^2) (hz : ‖z‖ ≤ L*r^3)
    (est : ‖m-(1+b+z)‖ ≤ L*r^4) (sm : 36*L^2*r^4 ≤ 1) :
    m ≠ 0 ∧ ‖Complex.log m-(b+z)‖ ≤ 10*L^2*r^4 := by
  have l0 := zero_le_one.trans lp
  have h : 3*L*r^2 ≤ 1/2 := by nlinarith only [sm,sq_nonneg (3*L*r^2-1/2)]
  have r1 : r ≤ 1 := by nlinarith only [rp,h,mul_le_mul_of_nonneg_right lp (sq_nonneg r)]
  have d : ‖b+z‖+L*r^4 ≤ 3*L*r^2 := by
    linarith only [norm_add_le b z,hb,hz,mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one rp r1 (show 2 ≤ 4 by decide)) l0,
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp r1 (show 2 ≤ 3 by decide)) l0]
  rw [add_assoc] at est
  obtain ⟨nz,e⟩ := log_from_row_jet est d h
  exact ⟨nz,e.trans (by nlinarith only [mul_le_mul_of_nonneg_right lp (show 0 ≤ L*r^4 by positivity)])⟩

theorem prod_expansion (m b z : Fin n → ℂ) (r : Fin n → ℝ) {L : ℝ}
    (lp : 1 ≤ L) (rp : ∀ i, 0 ≤ r i) (hb : ∀ i, ‖b i‖ ≤ L*r i^2)
    (hz : ∀ i, ‖z i‖ ≤ L*r i^3) (est : ∀ i, ‖m i-(1+b i+z i)‖ ≤ L*r i^4)
    (sm : 36*L^2*(∑i,r i^4) ≤ 1) :
    (∏i,m i) = Complex.exp (∑i,Complex.log (m i)) ∧
    ‖(∑i,Complex.log (m i))-((∑i,b i)+(∑i,z i))‖ ≤ 10*L^2*(∑i,r i^4) := by
  have all (i) := apply_log lp (rp i) (hb i) (hz i) (est i)
    ((mul_le_mul_of_nonneg_left (single_le_sum (f:=fun i=>r i^4)
      (fun j _ => by positivity) (mem_univ i)) (by positivity)).trans sm)
  constructor
  · rw [Complex.exp_sum]
    exact prod_congr rfl fun i _ => (Complex.exp_log (all i).1).symm
  rw [←sum_add_distrib,←sum_sub_distrib,Finset.mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ => (all i).2)

end SelfNormalized.WildCube.Product
end
end

/-! ## Pairing opposite orientations -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

theorem expansion {x g z : ℂ} {d : ℝ} (er : ‖x-(g+z)‖ ≤ d) (d1 : d ≤ 1) (z1 : ‖z‖ ≤ 1) :
    ‖Complex.exp x-Complex.exp g*(1+z)‖ ≤ exp g.re*(2*exp 1*d+‖z‖^2) := by
  let h := x-(g+z)
  have eq : Complex.exp x = Complex.exp g*(Complex.exp z*Complex.exp h) := by
    rw [←Complex.exp_add,←Complex.exp_add,show g+(z+h)=x by unfold h;ring]
  have diff : Complex.exp z*Complex.exp h-(1+z) =
      Complex.exp z*(Complex.exp h-1)+(Complex.exp z-1-z) := by ring
  have k : ‖Complex.exp z‖ ≤ exp 1 := by
    rw [Complex.norm_exp]; exact exp_le_exp.mpr ((Complex.re_le_norm _).trans z1)
  have v : ‖Complex.exp h-1‖ ≤ 2*d := (Complex.norm_exp_sub_one_le (er.trans d1)).trans
    (mul_le_mul_of_nonneg_left er (by norm_num))
  rw [eq,←mul_sub,norm_mul,Complex.norm_exp,diff]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_mul k v (norm_nonneg _) (exp_pos _).le)
    (Complex.norm_exp_sub_one_sub_id_le z1)).trans_eq (by ring)

theorem cancel_products (f g b z : Fin n → ℂ) (r : Fin n → ℝ) {L : ℝ}
    (lp : 1 ≤ L) (rp : ∀ i, 0 ≤ r i) (hb : ∀ i, ‖b i‖ ≤ L*r i^2)
    (hz : ∀ i, ‖z i‖ ≤ L*r i^3)
    (plus : ∀ i, ‖f i-(1+b i+z i)‖ ≤ L*r i^4)
    (minus : ∀ i, ‖g i-(1+b i-z i)‖ ≤ L*r i^4)
    (mp : 0 ≤ M) (yp : 1 ≤ y) (sq : (∑i,r i^2) ≤ M*y^2)
    (fo : (∑i,r i^4) ≤ β*y^4) (bp : 0 ≤ β)
    (sm : 36*L^2*(1+M)*β*y^6 ≤ 1) :
    ‖((∏i,f i)+(∏i,g i))/2-Complex.exp (∑i,b i)‖ ≤
      exp (∑i,b i).re*((20*exp 1+M)*L^2*β*y^6) := by
  have yn := zero_le_one.trans yp
  have ln := zero_le_one.trans lp
  have half : 36*L^2*β*y^6 ≤ 1 := le_trans (by
    nlinarith only [show 0 ≤ 36*L^2*M*β*y^6 by positivity]) sm
  have r4 : (∑i,r i^4) ≤ β*y^6 :=
    fo.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ yp (by decide)) bp)
  have tiny : 36*L^2*(∑i,r i^4) ≤ 1 :=
    (mul_le_mul_of_nonneg_left r4 (by positivity : 0 ≤ 36*L^2)).trans (by linarith only [half])
  obtain ⟨p,u⟩ := prod_expansion f b z r lp rp hb hz plus tiny
  obtain ⟨q,v⟩ := prod_expansion g b (fun i => -z i) r lp rp hb
    (fun i => by rw [norm_neg];exact hz i) (fun i => minus i) tiny
  rw [sum_neg_distrib] at v
  have zsq : ‖∑i,z i‖^2 ≤ M*L^2*β*y^6 := by
    have tri := (norm_sum_le univ z).trans (sum_le_sum fun i _ => hz i)
    rw [←mul_sum] at tri
    have cs := sum_mul_sq_le_sq_mul_sq univ r (fun i => r i^2)
    simp_rw [←pow_succ',←pow_mul] at cs
    apply (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
    rw [mul_pow]
    have s : 0 ≤ ∑i,r i^4 := sum_nonneg fun _ _ => by positivity
    apply (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul sq fo s (by positivity))) (sq_nonneg L)).trans_eq
    ring
  have z1 : ‖∑i,z i‖ ≤ 1 := by
    nlinarith only [zsq,sm,show 0 ≤ L^2*β*y^6 by positivity,show 0 ≤ M*L^2*β*y^6 by positivity]
  have d := mul_le_mul_of_nonneg_left r4 (show 0 ≤ 10*L^2 by positivity)
  have d1 : 10*L^2*(∑i,r i^4) ≤ 1 := by linarith only [tiny]
  have a := expansion u d1 z1
  have e := expansion v d1 (by rw [norm_neg];exact z1)
  rw [p,q]
  convert (norm_pair_le a (by rw [norm_neg] at e;exact e)).trans
    (mul_le_mul_of_nonneg_left (show 2*exp 1*(10*L^2*∑i,r i^4)+‖∑i,z i‖^2 ≤
      (20*exp 1+M)*L^2*β*y^6 by
        nlinarith only [zsq,mul_le_mul_of_nonneg_left d (exp_pos 1).le]) (exp_pos _).le) using 2
  ring

end SelfNormalized.WildCube.Product
end
end

/-! ## A fourth-order local bound -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

def cost (J H : ℝ) := 1+J^2+J^3+rowRemainder 1 H J
theorem remainder_nn (jp : 0 ≤ J) (H : ℝ) : 0 ≤ rowRemainder 1 H J := by
  unfold rowRemainder;positivity
theorem cost_ge (jp : 0 ≤ J) (H : ℝ) : 1 ≤ cost J H := by
  unfold cost
  linarith only [sq_nonneg J,pow_nonneg jp 3,remainder_nn jp H]

theorem one_jet (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : ℝ → ℂ)
    (um : Measurable u) (vm : Measurable v)
    {r : ℝ} (rp : 0 ≤ r) (ru : r ≤ 1) (yp : 1 ≤ y) (jp : 0 ≤ J) (hp : 0 ≤ H)
    (ub : ∀ᵐ x ∂μ, ‖u x‖ ≤ (J*y)*r) (vb : ∀ᵐ x ∂μ, ‖v x‖ ≤ (J*y)*r^2)
    (top : ∀ᵐ x ∂μ, (u x+v x).re ≤ H ∧ (-u x+v x).re ≤ H)
    (cu : ∫x,u x ∂μ = 0) (cv : ∫x,v x ∂μ = 0) :
    let f := fun (s : ℝ) => ∫x,Complex.exp ((s:ℂ)*u x+v x) ∂μ
    let b := ∫x,(u x)^2/2 ∂μ
    let z := ∫x,u x+u x*v x+(u x)^3/6 ∂μ
    ‖b‖ ≤ cost J H*(y*r)^2 ∧ ‖z‖ ≤ cost J H*(y*r)^3 ∧
      ‖f 1-(1+b+z)‖ ≤ cost J H*(y*r)^4 ∧ ‖f (-1)-(1+b-z)‖ ≤ cost J H*(y*r)^4 := by
  intro f b z
  have yn := zero_le_one.trans yp
  have j := mul_nonneg jp yn
  have ui : Integrable (fun x => (u x)^2/2) μ := by
    apply (integrable_const ((J*y*r)^2/2)).mono' (((um.pow_const 2).div_const _).aestronglyMeasurable)
    filter_upwards [ub] with x h
    rw [norm_div,norm_pow,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (by norm_num)
  have vi : Integrable v μ := (integrable_const (J*y*r^2)).mono' vm.aestronglyMeasurable vb
  have be : (∫x,v x+(u x)^2/2 ∂μ) = b := by rw [integral_add vi ui,cv,zero_add]
  have c := centered_row_coefficients μ u v (fun _ => r) um vm measurable_const j
    (ae_of_all _ fun _ => rp) (ae_of_all _ fun _ => ru) ub vb cu cv
  have a := paired_population_jet μ u v (fun _ => r) um vm (integrable_const _) j hp
    (ae_of_all _ fun _ => rp) (ae_of_all _ fun _ => ru) ub vb top
  have h1 := a 1 (Or.inl rfl)
  have h2 := a (-1) (Or.inr rfl)
  simp only [be,integral_const,measureReal_univ_eq_one,one_smul,Complex.ofReal_one,
    Complex.ofReal_neg,neg_mul,one_mul,←sub_eq_add_neg] at c h1 h2
  have h0 : rowRemainder 1 H J ≤ cost J H := by
    unfold cost;linarith only [sq_nonneg J,pow_nonneg jp 3]
  have w := mul_le_mul_of_nonneg_right ((rowRemainder_scale zero_le_one jp yp).trans
    (mul_le_mul_of_nonneg_right h0 (pow_nonneg yn 4))) (pow_nonneg rp 4)
  rw [show cost J H*y^4*r^4 = cost J H*(y*r)^4 by ring] at w
  refine ⟨c.1.trans ?_,c.2.trans ?_,by simpa [f,z] using h1.trans w,by simpa [f,z,sub_eq_add_neg] using h2.trans w⟩
  · have cl : J^2/2 ≤ cost J H := by
      unfold cost;linarith only [sq_nonneg J,pow_nonneg jp 3,remainder_nn jp H]
    exact le_trans (le_of_eq (by ring : (J*y)^2/2*r^2=J^2/2*(y*r)^2))
      (mul_le_mul_of_nonneg_right cl (sq_nonneg _))
  rw [sqrt_sq rp,show r^4 = (r^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  have cl : J^2+J^3/6 ≤ cost J H := by
    unfold cost;linarith only [pow_nonneg jp 3,remainder_nn jp H]
  have sl := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ yp (by decide : 2≤3)) (sq_nonneg J)
  have dl := mul_le_mul_of_nonneg_right cl (pow_nonneg yn 3)
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (J*y)^2+(J*y)^3/6 ≤ cost J H*y^3 by nlinarith only [sl,dl])
    (mul_nonneg rp (sq_nonneg r)))
  exact le_of_eq (by ring)

end SelfNormalized.WildCube.Product
end
end

/-! ## Products of independent row transforms -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def moment (μ : Measure ℝ) (u v : ℝ → ℂ) (s : ℝ) :=
  ∫x,Complex.exp ((s:ℂ)*u x+v x) ∂μ

theorem pair_integrals (u v : Fin n → ℝ → ℂ) (r : Fin n → ℝ)
    (um : ∀ i, Measurable (u i)) (vm : ∀ i, Measurable (v i))
    (rp : ∀ i, 0 ≤ r i) (ru : ∀ i, r i ≤ 1)
    (yp : 1 ≤ y) (jp : 0 ≤ J) (hp : 0 ≤ H)
    (ub : ∀ i, ∀ᵐ x ∂μ, ‖u i x‖ ≤ (J*y)*r i)
    (vb : ∀ i, ∀ᵐ x ∂μ, ‖v i x‖ ≤ (J*y)*r i^2)
    (top : ∀ i, ∀ᵐ x ∂μ, (u i x+v i x).re ≤ H ∧ (-u i x+v i x).re ≤ H)
    (cu : ∀ i, ∫x,u i x ∂μ = 0) (cv : ∀ i, ∫x,v i x ∂μ = 0)
    (mp : 0 ≤ M) (sq : ∑i,r i^2 ≤ M) (fo : ∑i,r i^4 ≤ β) (bp : 0 ≤ β)
    (sm : 36*(cost J H)^2*(1+M)*β*y^6 ≤ 1) :
    ‖((∏i,moment μ (u i) (v i) 1)+(∏i,moment μ (u i) (v i) (-1)))/2-
      Complex.exp (∑i,∫x,(u i x)^2/2 ∂μ)‖ ≤
      exp (∑i,∫x,(u i x)^2/2 ∂μ).re*((20*exp 1+M)*(cost J H)^2*β*y^6) := by
  have a (i) := one_jet μ (u i) (v i) (um i) (vm i) (rp i) (ru i) yp jp hp
    (ub i) (vb i) (top i) (cu i) (cv i)
  have yn := zero_le_one.trans yp
  apply cancel_products _ _ _ (fun i => ∫x,u i x+u i x*v i x+(u i x)^3/6 ∂μ)
    (fun i => y*r i) (cost_ge jp H) (fun i => mul_nonneg yn (rp i))
    (fun i => (a i).1) (fun i => (a i).2.1) (fun i => (a i).2.2.1) (fun i => (a i).2.2.2)
    mp yp _ _ bp sm
  · simp only [mul_pow,←mul_sum];rw [mul_comm M];gcongr
  · simp only [mul_pow,←mul_sum];rw [mul_comm β];gcongr

end SelfNormalized.WildCube.Product
end
end

/-! ## The conditional multiplier law -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open ProjectionDisk
def lin (a ξ : V k) : ℝ := ∑i, ξ i*a i
def load (a ξ : V k) : ℂ := ∑i,contour 1 ξ i * (a i:ℂ)
def first (a ξ : V k) (x : ℝ) := load a ξ*(x:ℂ)
def second (d ξ : V k) (x : ℝ) := load d ξ*((x^2-1 : ℝ):ℂ)
def row (a d : V k) (s x : ℝ) : V k := fun j => s*a j*x+d j*(x^2-1)
def total (a d : Fin n → V k) (s : ℝ) (x : Fin n → ℝ) : V k :=
  fun j => ∑ i,row (a i) (d i) s (x i) j
def law (ν : ProbabilityMeasure ℝ) (a d : Fin n → V k) (s : ℝ) :=
  (Gaussian.weights ν n).map (total a d s)
theorem total_m (a d : Fin n → V k) (s : ℝ) : Measurable (total a d s) := by
  unfold total row;fun_prop
instance law_prob (ν : ProbabilityMeasure ℝ) (a d : Fin n → V k) (s : ℝ) :
    IsProbabilityMeasure (law ν a d s) := isProbabilityMeasure_map (total_m ..).aemeasurable

theorem load_id (a ξ : V k) : load a ξ = (lin a 1:ℂ)+(lin a ξ:ℂ)*Complex.I := by
  simpa only [src,Complex.ofReal_one,one_mul,linLoad,contourLoad] using
    real_load (fun _ : Unit => a) 1 ξ ()

theorem load_bound (a ξ : V k) : ‖load a ξ‖ ≤ (k:ℝ)*(1+sqrt (rowEnergy ξ))*‖a‖ := by
  simpa only [src,Complex.ofReal_one,abs_one,one_mul,contourLoad] using
    source_bound (fun _ : Unit => a) 1 ξ ()

theorem scalar_bound (a : V k) : |lin a 1| ≤ (k:ℝ)*‖a‖ :=
  real_load_bound (fun _ : Unit => a) ()

theorem row_eq (a d ξ : V k) (s x : ℝ) :
    load (row a d s x) ξ = (s:ℂ)*first a ξ x+second d ξ x := by
  unfold first second load row
  simp only [Finset.sum_mul,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro j _
  push_cast; ring

theorem total_eq (a d : Fin n → V k) (s : ℝ) (x : Fin n → ℝ) (ξ : V k) :
    load (total a d s x) ξ =
      ∑ i,((s:ℂ)*first (a i) ξ (x i)+second (d i) ξ (x i)) := by
  simp_rw [←row_eq]
  unfold load total
  simp only [Complex.ofReal_sum,Finset.mul_sum]
  rw [sum_comm]

theorem transform_eq (ν : ProbabilityMeasure ℝ) (a d : Fin n → V k) (s : ℝ) (ξ : V k) :
    transform (law ν a d s) (fun _=>1) id 1 ξ =
    ∏i,moment (ν:Measure ℝ) (first (a i) ξ) (second (d i) ξ) s := by
  rw [transform_as_laplace];simp only [id,Complex.ofReal_one,one_mul]
  unfold law
  rw [integral_map (total_m ..).aemeasurable
    (show AEStronglyMeasurable (fun x:V k=>Complex.exp (∑j,contour 1 ξ j*(x j:ℂ))) _ by
      apply Continuous.aestronglyMeasurable;fun_prop)]
  change (∫x,Complex.exp (load (total a d s x) ξ) ∂Gaussian.weights ν n) = _
  simp_rw [total_eq,Complex.exp_sum]
  letI : MeasureSpace ℝ := ⟨(ν:Measure ℝ)⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) := ν.2
  exact integral_fintype_prod_eq_prod (E:=fun _=>ℝ) (Fin n)
    (fun i x=>Complex.exp ((s:ℂ)*first (a i) ξ x+second (d i) ξ x))

end SelfNormalized.WildCube.Product
end
end

/-! ## Quadratic forms and normalization -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open ProjectionDisk
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
def Gram (a : Fin n → V k) (A : Mat k) := ∀ i j, (∑l,a l i*a l j) = (A*A.transpose) i j
def Spectral (A : Mat k) (κ K : ℝ) := ∀v:V k,
  κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
    GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v

theorem Gram.form {a : Fin n → V k} {A : Mat k} (g : Gram a A) (ξ : V k) :
    GaussianOrthant.bil (A*A.transpose) ξ ξ = ∑i,(lin (a i) ξ)^2 := by
  unfold GaussianOrthant.bil
  unfold Gram at g
  simp_rw [←g,Finset.sum_mul,Finset.mul_sum]
  rw [show (∑i,(lin (a i) ξ)^2) = ∑i,∑j,∑l,ξ j*(a i j*a i l*ξ l) by
    apply sum_congr rfl;intro i _
    unfold lin;rw [sq,Finset.sum_mul]
    apply sum_congr rfl;intro j _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l _ => by ring]
  rw [sum_comm (f:=fun i j => ∑l,ξ j*(a i j*a i l*ξ l))]
  exact sum_congr rfl fun j _ => sum_comm

theorem sq_int (h : matching ν B) : Integrable (fun x : ℝ => x^2) (ν:Measure ℝ) := by
  apply (integrable_const (B^2)).mono' (by fun_prop)
  filter_upwards [h.2.1] with x b
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) b 2

theorem first_mean (h : matching ν B) (a ξ : V k) :
    (∫x,first a ξ x ∂(ν:Measure ℝ)) = 0 := by
  unfold first
  rw [integral_const_mul,integral_complex_ofReal,h.2.2.1,Complex.ofReal_zero,mul_zero]

theorem second_mean (h : matching ν B) (d ξ : V k) :
    (∫x,second d ξ x ∂(ν:Measure ℝ)) = 0 := by
  unfold second
  rw [integral_const_mul,integral_complex_ofReal,integral_sub (sq_int h) (integrable_const _),
     integral_const,measureReal_univ_eq_one,one_smul,h.2.2.2.1,sub_self,Complex.ofReal_zero,mul_zero]

theorem first_sq (h : matching ν B) (a ξ : V k) :
    (∫x,(first a ξ x)^2/2 ∂(ν:Measure ℝ)) = (load a ξ)^2/2 := by
  simp_rw [first,mul_pow,←Complex.ofReal_pow]
  rw [integral_div,integral_const_mul,integral_complex_ofReal,h.2.2.2.1,Complex.ofReal_one,mul_one]

theorem Gram.reference {a : Fin n → V k} {A : Mat k} (g : Gram a A) (h : matching ν B) (ξ : V k) :
    Complex.exp (∑i,∫x,(first (a i) ξ x)^2/2 ∂(ν:Measure ℝ)) =
      transform (ProjectedSandwich.factorLaw A) (fun _=>1) id 1 ξ := by
  rw [gaussian_physical_transform,CutProjection.gram_symbol _ _ (rfl : A*A.transpose=A*A.transpose)]
  unfold Gram at g
  simp_rw [first_sq h,←g,Complex.ofReal_sum,Finset.mul_sum]
  rw [←Finset.sum_div]
  congr 2
  rw [sum_comm (f:=fun i j => ∑l,contour 1 ξ i*contour 1 ξ j*
    ((a l i*a l j:ℝ):ℂ))]
  conv_rhs => enter [2,j];rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold load;rw [sq,Finset.sum_mul]
  apply sum_congr rfl;intro j _
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro l _
  push_cast;ring

end SelfNormalized.WildCube.Product
end
end

/-! ## Tilting estimates -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
def amp (J : ℝ) := (exp J+2)*J^2
theorem bounded_int {f : ℝ → ℝ} (fm : Measurable f) (b : ∀ᵐ x ∂μ, |f x| ≤ B) :
    Integrable f μ := (integrable_const B).mono' fm.aestronglyMeasurable b

theorem tilt_mean {f : ℝ → ℝ} {r : ℝ} (fm : Measurable f)
    (fc : (∫x,f x ∂μ)=0) (jp : 0 ≤ J) (ru : r ≤ 1)
    (bound : ∀ᵐ x ∂μ, |f x| ≤ J*r) :
    Integrable (fun x => exp (f x)) μ ∧ (∫x,exp (f x) ∂μ) ≤ 1+amp J*r^2 := by
  have g : ∀ᵐ x ∂μ, |f x| ≤ J := bound.mono fun _ e => e.trans (mul_le_of_le_one_right jp ru)
  have a : Integrable (fun x => exp (f x)) μ :=
    (integrable_const (exp J)).mono' fm.exp.aestronglyMeasurable (by
      filter_upwards [g] with x e
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans e))
  have i := bounded_int fm g
  have k := (integrable_const (1+amp J*r^2)).add i
  refine ⟨a,(integral_mono_ae a k ?_).trans_eq ?_⟩
  · filter_upwards [bound,g] with x e u
    have t := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs] at t
    change exp (f x) ≤ 1+amp J*r^2+f x
    unfold amp
    nlinarith only [exp_le_quadratic _ _ u,
      mul_le_mul_of_nonneg_left t (show 0 ≤ exp J+2 by positivity)]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) i,integral_const,measureReal_univ_eq_one,one_smul,fc,add_zero]

theorem tilt_damping {f g : ℝ → ℝ} {r δ : ℝ} (fm : Measurable f) (gm : Measurable g)
    (fc : (∫x,f x ∂μ)=0) (jp : 0 ≤ J) (ru : r ≤ 1)
    (bound : ∀ᵐ x ∂μ, |f x| ≤ J*r) (gap : δ ≤ 1-‖phi μ g‖) :
    ‖∫x,Complex.exp ((f x:ℂ)+(g x:ℂ)*Complex.I) ∂μ‖ ≤ exp (amp J*r^2-exp (-J)*δ) := by
  obtain ⟨ai,am⟩ := tilt_mean fm fc jp ru bound
  let q := fun x => Complex.exp ((g x:ℂ)*Complex.I)
  let v := exp (-J)
  have vp : 0 < v := exp_pos _
  have qm : Measurable q := by unfold q;fun_prop
  have norm (x) : ‖q x‖=1 := Complex.norm_exp_ofReal_mul_I _
  have iq : Integrable q μ := (integrable_const (1:ℝ)).mono' qm.aestronglyMeasurable
    (ae_of_all _ fun x => (norm x).le)
  let h := fun x => ((exp (f x)-v:ℝ):ℂ)*q x
  have ah := ai.sub (integrable_const v)
  have b : ∀ᵐ x ∂μ, ‖h x‖ ≤ exp (f x)-v := by
    filter_upwards [bound] with x ex
    have u : v ≤ exp (f x) := exp_le_exp.mpr (abs_le.mp (ex.trans
      (mul_le_of_le_one_right jp ru))).1
    unfold h
    rw [norm_mul,norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u),mul_one]
  have ih : Integrable h μ := ah.mono' (show Measurable h by unfold h;fun_prop).aestronglyMeasurable b
  have eq (x) : Complex.exp ((f x:ℂ)+(g x:ℂ)*Complex.I) = h x+(v:ℂ)*q x := by
    rw [Complex.exp_add,←Complex.ofReal_exp]
    change _*q x=_
    unfold h
    push_cast;ring
  simp_rw [eq]
  rw [integral_add ih (iq.const_mul _),integral_const_mul]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos vp]
  have t := norm_integral_le_of_norm_le ah b
  simp only [Pi.sub_apply] at t
  rw [integral_sub ai (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at t
  change ‖∫x,h x ∂μ‖ ≤ (∫x,exp (f x) ∂μ)-v at t
  change δ ≤ 1-‖∫x,q x ∂μ‖ at gap
  apply le_trans _ (Real.add_one_le_exp _)
  change _ ≤ amp J*r^2-v*δ+1
  linarith only [t,am,mul_le_mul_of_nonneg_left gap vp.le]

end SelfNormalized.WildCube.Product
end
end

/-! ## Leverage and damping -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

def fraction (k : ℕ) (κ : ℝ) := κ/(1+κ+2*(k:ℝ)^2)
theorem sum_min (u : Fin n → ℝ) (un : ∀ i, 0 ≤ u i) (kp : 0 < κ)
    (bp : 0 < β) {E : ℝ} (ep : 0 ≤ E) (lo : κ*E ≤ ∑i,u i)
    (hi : (∑i,(u i)^2) ≤ (k:ℝ)^2*β*E^2) :
    (κ*fraction k κ/2)*min E β⁻¹ ≤ ∑i,min 1 (u i) := by
  rcases ep.eq_or_lt with e|e
  · rw [←e,min_eq_left (by positivity : 0 ≤ β⁻¹),mul_zero]
    exact sum_nonneg fun i _ => le_min zero_le_one (un i)
  let d := fraction k κ
  let m := min E β⁻¹
  let t := d*m/E
  have dp : 0 < d := by unfold d fraction;positivity
  have dp1 : d ≤ 1 := (div_le_one (by positivity : 0 < 1+κ+2*(k:ℝ)^2)).mpr
    (by linarith only [sq_nonneg (k:ℝ)])
  have mp : 0 ≤ m := by unfold m;positivity
  have mt : β*m ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (min_le_right E β⁻¹) bp.le).trans
    rw [mul_inv_cancel₀ bp.ne']
  have tu : t ≤ 1 := (div_le_one e).mpr
    ((mul_le_of_le_one_left mp dp1).trans (min_le_left ..))
  have tn : 0 ≤ t := by unfold t;positivity
  have pt (i) : t*u i-t^2*(u i)^2 ≤ min 1 (u i) := by
    apply le_min
    · nlinarith only [sq_nonneg (t*u i-1/2)]
    exact (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (mul_le_of_le_one_left (un i) tu)
  apply le_trans _ (sum_le_sum (fun i _ => pt i))
  rw [sum_sub_distrib,←mul_sum,←mul_sum]
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_left lo tn)
    (mul_le_mul_of_nonneg_left hi (sq_nonneg t)))
  have dd : 2*(k:ℝ)^2*d ≤ κ := by
    have q : d*(1+κ+2*(k:ℝ)^2)=κ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [q,dp,mul_pos dp kp]
  have dm := mul_le_mul dd mt (mul_nonneg bp.le mp) kp.le
  rw [show t*(κ*E)-t^2*((k:ℝ)^2*β*E^2)=
    d*m*κ-(d*m/2)*(2*(k:ℝ)^2*d*(β*m)) by unfold t;field_simp;ring]
  change κ*d/2*m ≤ _
  linarith only [mul_le_mul_of_nonneg_left dm (mul_nonneg dp.le mp)]

theorem lin_sq (a ξ : V k) : (lin a ξ)^2 ≤ rowEnergy ξ*((k:ℝ)*‖a‖^2) := by
  have e := sum_mul_sq_le_sq_mul_sq univ ξ a
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (energy_nonneg _)
  have t (i) : (a i)^2 ≤ ‖a‖^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a i) 2
  exact (sum_le_sum (fun i _=>t i)).trans_eq (by simp)

theorem leverage {a : Fin n → V k} {A : Mat k} (g : Gram a A)
    (ss : Spectral A κ K) (kp : 0 < κ) (bp : 0 < β)
    (fo : ∑i,‖a i‖^4 ≤ β) (ξ : V k) :
    (κ*fraction k κ/2)*min (rowEnergy ξ) β⁻¹ ≤ ∑i,min 1 ((lin (a i) ξ)^2) := by
  have lo := (ss ξ).1
  rw [g.form] at lo
  apply sum_min _ (fun i => sq_nonneg _) kp bp (energy_nonneg _) lo
  have c : (∑i,((lin (a i) ξ)^2)^2) ≤ ∑i,(k:ℝ)^2*(rowEnergy ξ)^2*‖a i‖^4 := by
    apply sum_le_sum
    intro i _
    exact (pow_le_pow_left₀ (sq_nonneg _) (lin_sq (a i) ξ) 2).trans_eq (by ring)
  rw [←mul_sum] at c
  apply c.trans
  exact (mul_le_mul_of_nonneg_left fo (by positivity : 0 ≤ (k:ℝ)^2*(rowEnergy ξ)^2)).trans_eq (by ring)

end SelfNormalized.WildCube.Product
end
end

/-! ## Conditional phases -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open WildFitted
def phase (a d ξ : V k) (s x : ℝ) := s*lin a ξ*x+lin d ξ*(x^2-1)
theorem phase_m (a d ξ : V k) (s : ℝ) : Measurable (phase a d ξ s) := by
  unfold phase;fun_prop
theorem phase_zero (h : matching ν B) (a d ξ : V k) (s : ℝ) :
    (∫x,phase a d ξ s x ∂(ν:Measure ℝ)) = 0 := by
  have i : Integrable (fun x => x) (ν:Measure ℝ) := bounded_int measurable_id h.2.1
  have d2 : Integrable (fun x : ℝ => x^2-1) (ν:Measure ℝ) := (sq_int h).sub (integrable_const _)
  unfold phase
  rw [integral_add (i.const_mul _) (d2.const_mul _),integral_const_mul,integral_const_mul,
    h.2.2.1,integral_sub (sq_int h) (integrable_const _),h.2.2.2.1,integral_const,
    measureReal_univ_eq_one,one_smul]; ring

theorem phase_eq (a d ξ : V k) (s x : ℝ) :
    (s:ℂ)*first a ξ x+second d ξ x =
      (phase a d 1 s x:ℂ)+(phase a d ξ s x:ℂ)*Complex.I := by
  unfold first second phase
  rw [load_id,load_id d]
  push_cast;ring

def Gap (ν : ProbabilityMeasure ℝ) (δ : ℝ) :=
  ∀ a b c:ℝ, δ*min 1 (a^2+b^2+c^2) ≤
    1-‖phi (ν:Measure ℝ) (cubicPhase a b c)‖^2

theorem phase_gap {δ : ℝ} (gap : Gap ν δ) (dp : 0 < δ)
    (a d ξ : V k) {s : ℝ} (su : |s|=1) :
    δ/2*min 1 ((lin a ξ)^2) ≤ 1-‖phi (ν:Measure ℝ) (phase a d ξ s)‖ := by
  let b := lin d ξ
  let z := s*lin a ξ
  have eq : phi (ν:Measure ℝ) (phase a d ξ s) =
      Complex.exp ((-b:ℝ)*Complex.I)*phi (ν:Measure ℝ) (cubicPhase z b 0) := by
    unfold phi
    rw [←integral_const_mul]
    apply integral_congr_ae;apply ae_of_all;intro x
    dsimp only
    rw [←Complex.exp_add]
    congr 1
    unfold phase cubicPhase b z
    push_cast;ring
  have z2 : z^2=(lin a ξ)^2 := by unfold z;rw [mul_pow,←sq_abs s,su,one_pow,one_mul]
  rw [eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have cost := (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (show (lin a ξ)^2 ≤ z^2+b^2+(0:ℝ)^2 by
      rw [z2];linarith only [sq_nonneg b])) dp.le).trans (gap z b 0)
  nlinarith only [cost,sq_nonneg (1-‖phi (ν:Measure ℝ) (cubicPhase z b 0)‖)]

def budget (k : ℕ) (B J : ℝ) := (k:ℝ)*(B+J*(B^2+1))

theorem weight_control (h : matching ν B) : 0 ≤ B := by
  obtain ⟨x,b⟩ := h.2.1.exists
  exact (abs_nonneg _).trans b

theorem budget_nn (k : ℕ) (bp : 0 ≤ B) (jp : 0 ≤ J) : 0 ≤ budget k B J := by
  unfold budget; positivity

theorem phase_bound (h : matching ν B) {a d : V k} (r : ‖a‖ ≤ 1)
    (jp : 0 ≤ J) (d0 : ‖d‖ ≤ J*‖a‖^2) {s : ℝ} (su : |s|=1) :
    ∀ᵐ x ∂(ν:Measure ℝ), |phase a d 1 s x| ≤ budget k B J*‖a‖ := by
  filter_upwards [h.2.1] with x hx
  have q : |x^2-1| ≤ B^2+1 := (abs_sub ..).trans
    (by rw [abs_pow,abs_one]; exact add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) _)
  have t : ‖d‖ ≤ J*‖a‖ := d0.trans (mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_of_le_one (norm_nonneg a) r (by decide : 1≤2)) jp)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_mul,su,one_mul]
  apply (add_le_add (mul_le_mul (scalar_bound a) hx (abs_nonneg _) (by positivity))
    (mul_le_mul ((scalar_bound d).trans (mul_le_mul_of_nonneg_left t (by positivity))) q
      (abs_nonneg _) (by positivity))).trans_eq
  unfold budget;ring

end SelfNormalized.WildCube.Product
end
end

/-! ## The outer frequency range -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

variable {a d : Fin n → V k} {A : Mat k} {s δ : ℝ}

structure Frame (a d : Fin n → V k) (A : Mat k) (κ K J β : ℝ) : Prop where
  gram : Gram a A
  diag : ∀i,(A*A.transpose) i i=1
  spec : Spectral A κ K
  unit : ∀i,‖a i‖ ≤ 1
  sq : ∑i,‖a i‖^2 ≤ (k:ℝ)
  fo : ∑i,‖a i‖^4 ≤ β
  quad : ∀i,‖d i‖ ≤ J*‖a i‖^2

theorem Frame.tilt (fr : Frame a d A κ K J β) (h : matching ν B) (jp : 0 ≤ J) (su : |s|=1) :
    Integrable (fun x => exp (dot 1 x)) (law ν a d s) := by
  let L := budget k B J
  have lp := budget_nn k (weight_control h) jp
  rw [law,integrable_map_measure (by apply Measurable.aestronglyMeasurable;unfold dot;fun_prop)
    (total_m ..).aemeasurable]
  have all : ∀ᵐ w ∂Gaussian.weights ν n, ∀i, |phase (a i) (d i) 1 s (w i)| ≤ L*‖a i‖ := by
    rw [ae_all_iff]
    intro i
    exact (PositiveScalar.eval_preserve (ν:Measure ℝ) i).quasiMeasurePreserving.ae
      (phase_bound h (fr.unit i) jp (fr.quad i) su)
  apply (integrable_const (exp ((n:ℝ)*L))).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold dot total row;fun_prop)
  filter_upwards [all] with w hw
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  have eq : dot 1 (total a d s w) = ∑i,phase (a i) (d i) 1 s (w i) := by
    unfold dot total row phase lin
    simp only [Pi.one_apply,one_mul,Finset.mul_sum,Finset.sum_mul,←sum_add_distrib]
    rw [sum_comm]
  rw [eq]
  apply (sum_le_sum (fun i _ => (le_abs_self _).trans ((hw i).trans
    (mul_le_of_le_one_right lp (fr.unit i))))).trans_eq
  simp [L]

def damping (k : ℕ) (κ L δ : ℝ) := exp (-L)*(δ/2)*(κ*fraction k κ/2)
def height (k : ℕ) (L : ℝ) := exp (amp L*k)

theorem Frame.far (fr : Frame a d A κ K J β) (h : matching ν B)
    (jp : 0 ≤ J) (kp : 0 < κ) (bp : 0 < β) (su : |s|=1) (dp : 0 < δ)
    (gap : Gap ν δ) (ξ : V k) :
    let L := budget k B J
    ‖transform (law ν a d s) (fun _=>1) id 1 ξ‖ ≤
      height k L*exp (-(damping k κ L δ)*min (rowEnergy ξ) β⁻¹) := by
  intro L
  let r := fun i => ‖a i‖
  let w := fun i => min 1 ((lin (a i) ξ)^2)
  have lp := budget_nn k (weight_control h) jp
  have pt (i) : ‖moment (ν:Measure ℝ) (first (a i) ξ) (second (d i) ξ) s‖ ≤
      exp (amp L*r i^2-exp (-L)*(δ/2*w i)) := by
    unfold moment
    simp_rw [phase_eq]
    exact tilt_damping (phase_m ..) (phase_m ..) (phase_zero h ..) lp (fr.unit i)
      (phase_bound h (fr.unit i) jp (fr.quad i) su) (phase_gap gap dp _ _ _ su)
  rw [transform_eq,norm_prod]
  apply (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => pt i)).trans
  rw [←Real.exp_sum,height,←Real.exp_add]
  apply exp_le_exp.mpr
  rw [sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,damping]
  have x := mul_le_mul_of_nonneg_left fr.sq (by unfold amp;positivity : 0 ≤ amp L)
  have y := mul_le_mul_of_nonneg_left (leverage fr.gram fr.spec kp bp fr.fo ξ)
    (by positivity : 0 ≤ exp (-L)*(δ/2))
  unfold r w
  linarith only [x,y]

end SelfNormalized.WildCube.Product
end
end

/-! ## The inner frequency range -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

variable {a d : Fin n → V k} {A : Mat k} {s δ : ℝ}

theorem uni {a d ξ : V k} (h : matching ν B) (jp : 0 ≤ J)
    (r : ‖a‖ ≤ 1) (q : ‖d‖ ≤ J*‖a‖^2) :
    let L := budget k B J
    let y := 1+sqrt (rowEnergy ξ)
    (∀ᵐ x ∂(ν:Measure ℝ), ‖first a ξ x‖ ≤ L*y*‖a‖) ∧
    (∀ᵐ x ∂(ν:Measure ℝ), ‖second d ξ x‖ ≤ L*y*‖a‖^2) ∧
    (∀ᵐ x ∂(ν:Measure ℝ), (first a ξ x+second d ξ x).re ≤ L ∧
      (-first a ξ x+second d ξ x).re ≤ L) := by
  intro L y
  have bp := weight_control h
  have yp : 0 ≤ y := by unfold y;positivity
  have lp : 0 ≤ L := budget_nn _ bp jp
  constructor
  · filter_upwards [h.2.1] with x hx
    rw [first,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul (load_bound a ξ) hx (abs_nonneg _) (by positivity)).trans
    have v : B ≤ B+J*(B^2+1) := le_add_of_nonneg_right (by positivity)
    change k*y*‖a‖*B ≤ _
    unfold L budget
    nlinarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ k*y*‖a‖ by positivity)]
  constructor
  · filter_upwards [h.2.1] with x hx
    rw [second,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have t : |x^2-1| ≤ B^2+1 := (abs_sub ..).trans (by
      rw [abs_pow,abs_one];exact add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) _)
    apply (mul_le_mul ((load_bound d ξ).trans (mul_le_mul_of_nonneg_left q (by positivity)))
      t (abs_nonneg _) (by positivity)).trans
    change k*y*(J*‖a‖^2)*(B^2+1) ≤ _
    unfold L budget
    nlinarith only [show 0 ≤ k*y*B*‖a‖^2 by positivity]
  filter_upwards [phase_bound h r jp q (by norm_num : |(1:ℝ)|=1),
    phase_bound h r jp q (by norm_num : |(-1:ℝ)|=1)] with x p m
  have z (s : ℝ) (b : |phase a d 1 s x| ≤ L*‖a‖) :
      ((s:ℂ)*first a ξ x+second d ξ x).re ≤ L := by
    rw [phase_eq]
    simpa using (le_abs_self _).trans (b.trans (mul_le_of_le_one_right lp r))
  constructor
  · simpa using z 1 p
  simpa using z (-1) m

def localSize (k : ℕ) (L : ℝ) := 36*(cost L L)^2*(1+k)
def errorSize (k : ℕ) (L K : ℝ) := exp (K*k/2)*((20*exp 1+k)*(cost L L)^2)

theorem Frame.near (fr : Frame a d A κ K J β) (h : matching ν B)
    (jp : 0 ≤ J) (bp : 0 < β) {c : ℝ} (cl : c ≤ κ/2) (ξ : V k) :
    let L := budget k B J
    let y := 1+sqrt (rowEnergy ξ)
    localSize k L*β*y^6 ≤ 1 →
    ‖(transform (law ν a d 1) (fun _=>1) id 1 ξ+transform (law ν a d (-1)) (fun _=>1) id 1 ξ)/2-
       transform (ProjectedSandwich.factorLaw A) (fun _=>1) id 1 ξ‖ ≤
     errorSize k L K*β*y^6*exp (-c*rowEnergy ξ) := by
  intro L y low
  have u (i) := uni (ξ:=ξ) h jp (fr.unit i) (fr.quad i)
  have lp := budget_nn k (weight_control h) jp
  have g := fr.gram.reference h ξ
  rw [transform_eq,transform_eq,←g]
  apply (pair_integrals (μ:=(ν:Measure ℝ)) (fun i=>first (a i) ξ) (fun i=>second (d i) ξ)
    (fun i=>‖a i‖) (by intro i;unfold first;fun_prop) (by intro i;unfold second;fun_prop)
    (fun i=>norm_nonneg _) fr.unit (show 1 ≤ y by unfold y;exact le_add_of_nonneg_right (sqrt_nonneg _))
    lp lp (fun i=>(u i).1) (fun i=>(u i).2.1) (fun i=>(u i).2.2)
    (fun i=>first_mean h ..) (fun i=>second_mean h ..) (Nat.cast_nonneg _) fr.sq fr.fo bp.le low).trans
  rw [←Complex.norm_exp,g]
  have e := energy_nonneg ξ
  have damp := (gaussian_contour_damping A fr.spec ξ).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (show -(κ/2)*rowEnergy ξ ≤ -c*rowEnergy ξ by nlinarith only [mul_le_mul_of_nonneg_right cl e]))
      (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_right damp (by unfold y;positivity)).trans_eq
  unfold errorSize L
  ring

end SelfNormalized.WildCube.Product
end
end

/-! ## Inversion for paired affine events -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open ProjectedSandwich (event factorLaw)

/-- Opposite orientations of the numerator with the same quadratic perturbation.
One bound applies to every row count and every permitted array. -/
theorem paired_affine (k : ℕ) (h : matching ν B) (jp : 0 ≤ J) (kp : 0 < κ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (a d : Fin n → V k) (A : Mat k) {β : ℝ},
      0 < β → Frame a d A κ K J β → ∀ (s : Fin k → Bool) (t : V k), 0 ≤ ∑i,t i →
      |((law ν a d 1).real (event s t)+(law ν a d (-1)).real (event s t))/2-
        (factorLaw A).real (event s t)| ≤ C*β := by
  obtain ⟨δ,dp,gap⟩ := WildFitted.cubic_uniform_gap (ν:Measure ℝ) h.1
  let L := budget k B J
  let c := min (damping k κ L δ) (κ/2)
  have cp : 0 < c := by unfold c damping fraction;positivity
  have lp : 1 ≤ cost L L := cost_ge (budget_nn _ (weight_control h) jp) _
  have l0 := zero_lt_one.trans_le lp
  have xp : 0 < localSize k L := by unfold localSize;positivity
  have yp : 0 < height k L := exp_pos _
  have zp : 0 ≤ errorSize k L K := by unfold errorSize;positivity
  obtain ⟨C,Cp,rate⟩ := two_band_integration k cp xp yp.le (exp_pos (K*k/2)).le zp
  obtain ⟨N,Nb⟩ := eventually_atTop.1 (rate.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (2*(k:ℝ)))))
  let D := exp ((k:ℝ)/2)*C*exp 1+2*(k:ℝ)+sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹))
  have Dp : 0 < D := by unfold D;positivity
  have Np := zero_lt_one.trans_le (Nb N le_rfl).2.1
  refine ⟨max N D,lt_max_of_lt_right Dp,?_⟩
  intro n a d A β bp fr s t tn
  let P := law ν a d 1
  let R := law ν a d (-1)
  let G := factorLaw A
  by_cases big : N ≤ β⁻¹
  swap
  · have ge := mul_le_mul_of_nonneg_right ((le_of_not_ge big).trans (le_max_left N D)) bp.le
    rw [inv_mul_cancel₀ bp.ne'] at ge
    apply le_trans _ ge
    change |(P.real (event s t)+R.real (event s t))/2-G.real (event s t)| ≤ 1
    have b (Q : Measure (V k)) [IsProbabilityMeasure Q] :
        Q.real (event s t) ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
    exact abs_le.mpr ⟨by linarith [(b P).1,(b R).1,(b G).2],by linarith [(b P).2,(b R).2,(b G).1]⟩
  obtain ⟨agg,one,dim⟩ := Nb _ big
  let Q := mixLaws P R
  have pi : Integrable (fun x=>exp (dot 1 x)) P := fr.tilt h jp (by norm_num)
  have mi : Integrable (fun x=>exp (dot 1 x)) R := fr.tilt h jp (by norm_num)
  let F := transform Q (fun _=>1) id 1
  let H := transform G (fun _=>1) id 1
  have pair (ξ) : F ξ = (transform P (fun _=>1) id 1 ξ+transform R (fun _=>1) id 1 ξ)/2 :=
    transform_mixture P R 1 ξ pi mi
  have far (ξ) : ‖F ξ‖ ≤ height k L*exp (-c*min (rowEnergy ξ) β⁻¹) := by
    rw [pair]
    apply (norm_pair_le (fr.far h jp kp bp (by norm_num : |(1:ℝ)|=1) dp gap ξ)
      (fr.far h jp kp bp (by norm_num : |(-1:ℝ)|=1) dp gap ξ)).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left ..)) (le_min (energy_nonneg _) (by positivity)))) yp.le
  have full (ξ) : ‖F ξ‖ ≤ height k L :=
    (far ξ).trans (mul_le_of_le_one_right yp.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (le_min (energy_nonneg _) (by positivity)))))
  have near (ξ) : localSize k L*β*(1+sqrt (rowEnergy ξ))^6 ≤ 1 →
      ‖F ξ-H ξ‖ ≤ errorSize k L K*β*(1+sqrt (rowEnergy ξ))^6*exp (-c*rowEnergy ξ) := by
    rw [pair];exact fr.near h jp bp (min_le_right ..) ξ
  have ref (ξ) : ‖H ξ‖ ≤ exp (K*k/2)*exp (-c*rowEnergy ξ) :=
    (gaussian_contour_damping A fr.spec ξ).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (energy_nonneg _)))
      (exp_pos _).le)
  have bb : (β⁻¹)⁻¹ ≤ β := (inv_inv _).le
  have paid := agg bb F H (transform_measurable Q 1) (transform_measurable G 1)
    full near (fun ξ _ => far ξ) ref
  have result := ordinary_orthant_from_integral Q G (ProjectedSandwich.factorLaw_marginal A fr.diag)
    t tn s (mix_integrable P R pi mi) (gaussian_tilt_integrable A 1) one dim bb Cp.le paid
  unfold Q at result
  rw [mix_real] at result
  exact result.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) bp.le)

end SelfNormalized.WildCube.Product
end
end

/-! ## One-coordinate concentration -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open Gaussian ProbabilityTheory
def scalar (u t w : ℝ) := u*w-(t/2)*u^2*(w^2-1)
def tangent (u : V n) (t : ℝ) (w : V n) := ∑i,scalar (u i) t (w i)
def scatter (u : V n) (w : V n) := ∑i,u i^2*(w i^2-1)
theorem tangent_m (u : V n) (t : ℝ) : Measurable (tangent u t) := by
  unfold tangent scalar;fun_prop
theorem scatter_m (u : V n) : Measurable (scatter u) := by unfold scatter;fun_prop

theorem scalar_gap {δ : ℝ} (gap : Gap ν δ) (dp : 0 < δ) (u t v : ℝ) :
    ‖phi (ν:Measure ℝ) (fun x => v*scalar u t x)‖ ≤ exp (-(δ/2)*min 1 ((u*v)^2)) := by
  let a : V 1 := fun _ => u
  let d : V 1 := fun _ => -(t/2)*u^2
  let ξ : V 1 := fun _ => v
  have b := phase_gap gap dp a d ξ (by norm_num : |(1:ℝ)|=1)
  have eq : phase a d ξ 1 = fun x => v*scalar u t x := by
    funext x
    simp only [phase,lin,Fin.sum_univ_one,a,ξ,d,scalar]
    ring
  rw [eq,show lin a ξ = u*v by simp [lin,a,ξ,mul_comm]] at b
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [b]

def damp (δ : ℝ) := δ/2*((1/4)*fraction 1 (1/4)/2)
theorem damp_pos {δ : ℝ} (dp : 0 < δ) : 0 < damp δ := by
  unfold damp fraction;positivity

theorem scalar_damping {δ : ℝ} (gap : Gap ν δ) (dp : 0 < δ) (u : V n)
    (bp : 0 < β) (sq : 1/4 ≤ ∑i,u i^2) (fo : ∑i,u i^4 ≤ β) (t v : ℝ) :
    ‖charFun ((weights ν n).map (tangent u t)) v‖ ≤ exp (-damp δ*min (v^2) β⁻¹) := by
  have eq : charFun ((weights ν n).map (tangent u t)) v =
      ∏i,phi (ν:Measure ℝ) (fun x => v*scalar (u i) t x) := by
    rw [charFun_apply_real,integral_map (tangent_m ..).aemeasurable
      (by apply Continuous.aestronglyMeasurable;fun_prop)]
    simp only [tangent,phi,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum,Complex.ofReal_mul]
    letI : MeasureSpace ℝ := ⟨(ν:Measure ℝ)⟩
    letI : IsProbabilityMeasure (volume : Measure ℝ) := ν.2
    exact integral_fintype_prod_eq_prod (E:=fun _=>ℝ) (Fin n)
      (fun i x=>Complex.exp (((v:ℂ)*(scalar (u i) t x:ℂ))*Complex.I))
  have lo : (1/4:ℝ)*v^2 ≤ ∑i,(u i*v)^2 := by
    simp_rw [mul_pow,←sum_mul]
    exact mul_le_mul_of_nonneg_right sq (sq_nonneg v)
  have hi : (∑i,((u i*v)^2)^2) ≤ (↑(1:ℕ):ℝ)^2*β*(v^2)^2 := by
    simp only [mul_pow,←sum_mul,Nat.cast_one,one_pow,one_mul,show ∀a:ℝ,(a^2)^2=a^4 from fun a=>by ring]
    exact mul_le_mul_of_nonneg_right fo (pow_nonneg (sq_nonneg v) 2 |>.trans_eq (by ring : (v^2)^2=v^4))
  have d := sum_min (fun i=>(u i*v)^2) (fun i=>sq_nonneg _) (by norm_num) bp (sq_nonneg v) lo hi
  rw [eq,norm_prod]
  apply (prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>scalar_gap gap dp (u i) t v)).trans
  rw [←Real.exp_sum,←mul_sum]
  apply exp_le_exp.mpr
  unfold damp
  linarith only [mul_le_mul_of_nonneg_left d dp.le]

theorem scalar_strip (h : matching ν B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (u : V n) {β : ℝ},
      0 < β → 1/4 ≤ ∑i,u i^2 → (∑i,u i^4) ≤ β → ∀t x r : ℝ, 0 ≤ r →
      (weights ν n).real {w | |tangent u t w-x| ≤ r} ≤ C*(r+β) := by
  obtain ⟨δ,dp,gap⟩ := WildFitted.cubic_uniform_gap (ν:Measure ℝ) h.1
  let c := damp δ
  have cp := damp_pos dp
  have c0 : 0 < c := cp
  let A := (sqrt (2*π))⁻¹*sqrt (π/c)
  have ap : 0 ≤ A := by unfold A;positivity
  refine ⟨exp (1/2)*(A+c⁻¹),by positivity,?_⟩
  intro n u β bp sq fo t x r rp
  let μ := (weights ν n).map (tangent u t)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map (tangent_m ..).aemeasurable
  have b := WildFourier.interval_from_fourier_plateau μ cp
    (scalar_damping gap dp u bp sq fo t) x (r+β) (by positivity)
  unfold μ at b
  rw [map_measureReal_apply (tangent_m ..) (by apply measurableSet_le <;> fun_prop)] at b
  refine (measureReal_mono (fun w z=>show |tangent u t w-x| ≤ r+β from
    le_trans z (le_add_of_nonneg_right bp.le)) (measure_ne_top _ _)).trans (b.trans ?_)
  have d : exp (-c*β⁻¹) ≤ c⁻¹*β := by
    rw [neg_mul,exp_neg,show c⁻¹*β=(c*β⁻¹)⁻¹ by rw [mul_inv,inv_inv]]
    exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp (c*β⁻¹)])
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  change (sqrt (2*π))⁻¹*((r+β)*sqrt (π/c))+exp (-c*β⁻¹) ≤ (A+c⁻¹)*(r+β)
  unfold A
  linarith only [d,mul_nonneg (inv_nonneg.mpr c0.le) rp]

end SelfNormalized.WildCube.Product
end
end

/-! ## Independent parts of the denominator -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open Gaussian Concentration ProbabilityTheory
theorem split_law (ν : ProbabilityMeasure ℝ) (I : Finset (Fin n)) :
    MeasurePreserving (mix (Z:=ℝ) I) ((weights ν n).prod (weights ν n)) (weights ν n) := by
  induction I using Finset.induction_on with
  | empty =>
    have e : mix (Z:=ℝ) (∅:Finset (Fin n)) = Prod.fst := by funext z i;simp [mix]
    rw [e]
    exact ⟨measurable_fst,by simp⟩
  | @insert j I hj ih =>
    rw [show mix (Z:=ℝ) (insert j I) = mix I ∘ exchange j by
      funext z; exact (exchange_mix I j hj z).symm]
    exact ih.comp (exchange_law (ν:Measure ℝ) j)

def part (I : Finset (Fin n)) (u : V n) : V n := fun i => if i∈I then u i else 0
theorem part_pow (I : Finset (Fin n)) (u : V n) (m : ℕ) (mp : m ≠ 0) :
    (∑i,(part I u i)^m) = ∑i∈I,u i^m := by
  simp [part,ite_pow,zero_pow mp,←sum_filter]

theorem part_four (I : Finset (Fin n)) (u : V n) :
    (∑i,(part I u i)^4) ≤ ∑i,u i^4 := by
  rw [part_pow I u _ (by norm_num)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)

theorem divide_energy (u : V n) (sq : ∑i,u i^2=1) (small : ∑i,u i^4 ≤ 1/16) :
    ∃ I : Finset (Fin n), 1/4 ≤ ∑i,(part I u i)^2 ∧ 1/4 ≤ ∑i,(part Iᶜ u i)^2 := by
  classical
  have point (i) : u i^2 ≤ 1/4 := by
    have f := (single_le_sum (f:=fun i=>u i^4) (fun i _=>by positivity) (mem_univ i)).trans small
    nlinarith only [f,sq_nonneg (u i^2-1/4)]
  have core (S : Finset (Fin n)) (en : 1/4 ≤ ∑i∈S,u i^2) :
      ∃ I : Finset (Fin n), 1/4 ≤ ∑i∈I,u i^2 ∧ (∑i∈I,u i^2) ≤ 1/2 := by
    induction S using Finset.induction_on with
    | empty => simp at en;norm_num at en
    | @insert i S ne ih =>
      by_cases b : 1/4 ≤ ∑j∈S,u j^2
      · exact ih b
      exact ⟨insert i S,en,by rw [sum_insert ne];linarith only [b,point i]⟩
  obtain ⟨I,l,r⟩ := core univ (by rw [sq];norm_num)
  refine ⟨I,?_,?_⟩
  · rwa [part_pow I u _ (by norm_num)]
  rw [part_pow Iᶜ u _ (by norm_num)]
  linarith only [r,sq,sum_add_sum_compl I (fun i=>u i^2)]

theorem tangents (I : Finset (Fin n)) (u : V n) (t : ℝ) (w : V n × V n) :
    tangent u t (mix I w) = tangent (part Iᶜ u) t w.1 + tangent (part I u) t w.2 := by
  unfold tangent
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : i∈I <;> simp [mix,part,e,scalar]

theorem scatters (I : Finset (Fin n)) (u : V n) (w : V n) :
    scatter u w = scatter (part I u) w + scatter (part Iᶜ u) w := by
  unfold scatter
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : i∈I <;> simp [part,e]

theorem scatter_left (I : Finset (Fin n)) (u : V n) (w : V n × V n) :
    scatter (part Iᶜ u) (mix I w) = scatter (part Iᶜ u) w.1 := by
  unfold scatter
  apply sum_congr rfl
  intro i _
  by_cases e : i∈I <;> simp [part,mix,e]

end SelfNormalized.WildCube.Product
end
end

/-! ## Mean-square denominator errors -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open ProbabilityTheory Gaussian Concentration
theorem scatter_sq (h : matching ν B) (u : V n) :
    Integrable (fun w => (scatter u w)^2) (weights ν n) ∧
      (∫w,(scatter u w)^2 ∂weights ν n) ≤ B^4*(∑i,u i^4) := by
  let μ := (ν:Measure ℝ)
  let f := fun x : ℝ => x^2-1
  have mf : Measurable f := by unfold f;fun_prop
  have sq : MemLp (fun x : ℝ=> x^2) 2 μ := by
    apply MemLp.of_bound (by fun_prop) (B^2)
    filter_upwards [h.2.1] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have fi : MemLp f 2 μ := sq.sub (memLp_const _)
  have mean : (∫x,f x ∂μ)=0 := by
    unfold f μ
    rw [integral_sub (sq_int h) (integrable_const _),integral_const,measureReal_univ_eq_one,
      one_smul,h.2.2.2.1,sub_self]
  have var : variance f μ ≤ B^4 := by
    rw [variance_def' fi,mean,zero_pow (by decide : 2 ≠ 0),sub_zero]
    have z : (∫x,(x^2)^2 ∂μ) ≤ B^4 := by
      apply (integral_mono_ae sq.integrable_sq (integrable_const _) ?_).trans_eq
      · rw [integral_const,measureReal_univ_eq_one,one_smul]
      filter_upwards [h.2.1] with x hx
      simpa only [←pow_mul,show 2*2=4 by rfl,Even.pow_abs (by decide : Even 4)] using
        pow_le_pow_left₀ (abs_nonneg _) hx 4
    have i : Integrable (fun x : ℝ=>(x^2)^2-2*x^2) μ :=
      sq.integrable_sq.sub ((sq_int h).const_mul _)
    simp_rw [show ∀x,(f^2) x=(x^2)^2-2*x^2+1 from fun x=>by
      change (x^2-1)^2=_;ring]
    rw [integral_add i (integrable_const _),integral_sub sq.integrable_sq ((sq_int h).const_mul _),
      integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,h.2.2.2.1]
    linarith only [z]
  constructor
  · have b := memLp_finset_sum' (univ:Finset (Fin n)) (fun i _ => (fi.comp_measurePreserving
        (PositiveScalar.eval_preserve μ i)).const_mul (u i^2))
    have e : scatter u = ∑i,fun x : V n => u i^2*(f (x i)) := by funext x;rw [Finset.sum_apply];rfl
    rw [e]
    exact b.integrable_sq
  have val := WildFitted.conditional_half_mse (I:=Fin n) (fun _=>μ) (fun _=>f)
    (fun _=>mf) (fun _=>fi) (fun i=>u i^2) univ 1 0
  simp only [mean,mul_zero,sum_const_zero,one_mul,sub_zero,zero_pow (by decide : 2≠0),
    add_zero,one_pow] at val
  apply val.trans_le
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left var (sq_nonneg (u i^2))).trans_eq (by ring)

end SelfNormalized.WildCube.Product
end
end

/-! ## Controlling a change of threshold -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open Gaussian Concentration
open scoped symmDiff
def strip (u v : V n) (t T : ℝ) := {w | |tangent u t w-t| ≤ 2*T*(scatter v w)^2}

theorem half_strip (h : matching ν B) {C : ℝ} (cp : 0 < C)
    (u : V n) (I : Finset (Fin n)) (fo : (∑i,u i^4) ≤ β)
    (t T : ℝ) (tp : 0 ≤ T)
    (anti : ∀ x r : ℝ, 0 ≤ r →
      (weights ν n).real {w | |tangent (part I u) t w-x| ≤ r} ≤ C*(r+β)) :
    (weights ν n).real (strip u (part Iᶜ u) t T) ≤ C*(2*T*B^4+1)*β := by
  let μ := weights ν n
  let S := strip u (part Iᶜ u) t T
  let v := part Iᶜ u
  have sm : MeasurableSet S := measurableSet_le ((tangent_m ..).sub_const _).abs
    (measurable_const.mul ((scatter_m _).pow_const 2))
  let X := mix (Z:=ℝ) I ⁻¹' S
  have xm := sm.preimage (mix_m I)
  have pp : μ.real S = (μ.prod μ).real X :=
    congrArg ENNReal.toReal ((split_law ν I).measure_preimage sm.nullMeasurableSet).symm
  obtain ⟨ii,eq⟩ := slice μ μ X xm
  obtain ⟨isq,sq⟩ := scatter_sq h v
  have sv := sq.trans (mul_le_mul_of_nonneg_left ((part_four Iᶜ u).trans fo) (by positivity))
  have ip : Integrable (fun w => 2*T*(scatter v w)^2) μ := isq.const_mul _
  have g : Integrable (fun w => C*(2*T*(scatter v w)^2+β)) μ :=
    (ip.add (integrable_const _)).const_mul _
  rw [show weights ν n = μ by rfl]
  change μ.real S ≤ _
  rw [pp,eq]
  apply (integral_mono ii g ?_).trans
  · rw [integral_const_mul,integral_add ip (integrable_const _),integral_const_mul,
      integral_const,measureReal_univ_eq_one,one_smul]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left sv (by positivity : 0 ≤ 2*T)) β) cp.le).trans_eq (by ring)
  intro w
  apply le_trans _ (anti (t-tangent v t w) (2*T*(scatter v w)^2) (by positivity))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change |tangent u t (mix I (w,z))-t| ≤ 2*T*(scatter (part Iᶜ u) (mix I (w,z)))^2 at hz
  rw [tangents,scatter_left] at hz
  change |tangent (part I u) t z-(t-tangent v t w)| ≤ _
  rw [show tangent (part I u) t z-(t-tangent v t w)=
    tangent v t w+tangent (part I u) t z-t by ring]
  exact hz

def exceed (u : V n) (t : ℝ) :=
  {w : V n | t*sqrt (∑i,(u i*w i)^2) < ∑i,u i*w i}

theorem linear_error (u w : V n) {t : ℝ} (tp : 0 ≤ t) (sq : ∑i,u i^2=1)
    (hit : w ∈ exceed u t ∆ {z | t < tangent u t z}) :
    |tangent u t w-t| ≤ t*(scatter u w)^2/2 := by
  let g := ∑i,(u i*w i)^2
  have gp : 0 ≤ g := sum_nonneg fun _ _=>sq_nonneg _
  have e : scatter u w = g-1 := by
    simp only [scatter,g,mul_sub,mul_one,sum_sub_distrib,sq,mul_pow]
  have id : tangent u t w = (∑i,u i*w i)-t/2*(scatter u w) := by
    simp only [tangent,scalar,scatter,sum_sub_distrib,Finset.mul_sum,mul_assoc]
  have b := mul_le_mul_of_nonneg_left (EmpiricalActual.sqrt_error gp) tp
  rw [←e] at b
  have hh := abs_le.mp (show |t*(sqrt g-1-scatter u w/2)| ≤ t*((scatter u w)^2/2)
    by rw [abs_mul,abs_of_nonneg tp]; exact b)
  change (t*sqrt g < ∑i,u i*w i) ∧ ¬ t < tangent u t w ∨
    t < tangent u t w ∧ ¬ t*sqrt g < ∑i,u i*w i at hit
  rcases hit with h|h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [id,h.1,h.2,hh.1,hh.2,mul_nonneg tp (sq_nonneg (scatter u w))]

end SelfNormalized.WildCube.Product
end
end

/-! ## Returning to the exact denominator -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open Gaussian
open scoped symmDiff
theorem move_cost (h : matching ν B) {T : ℝ} (tp : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (u : V n) {β : ℝ},
    0 < β → (∑i,u i^2)=1 → (∑i,u i^4) ≤ β → ∀t : ℝ, 0 ≤ t → t ≤ T →
    (weights ν n).real (exceed u t ∆ {w | t < tangent u t w}) ≤ C*β := by
  obtain ⟨C,cp,anti⟩ := scalar_strip h
  let Z := C*(2*T*B^4+1)
  have zp : 0 < Z := by unfold Z;positivity
  refine ⟨16+2*Z,by positivity,?_⟩
  intro n u β bp sq fo t lo hi
  by_cases sm : β ≤ 1/16
  swap
  · exact measureReal_le_one.trans (by linarith [mul_pos zp bp])
  obtain ⟨I,b,c⟩ := divide_energy u sq (fo.trans sm)
  have l := half_strip h cp u I fo t T tp (anti _ bp b ((part_four I u).trans fo) t)
  have r := half_strip h cp u Iᶜ fo t T tp (anti _ bp c ((part_four Iᶜ u).trans fo) t)
  rw [compl_compl] at r
  have inc : exceed u t ∆ {w | t < tangent u t w} ⊆
      strip u (part Iᶜ u) t T ∪ strip u (part I u) t T := by
    intro w hw
    have e := (linear_error u w lo sq hw).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi (sq_nonneg _)) (by norm_num))
    rw [scatters I] at e
    let a := scatter (part I u) w
    let b := scatter (part Iᶜ u) w
    have m : |tangent u t w-t| ≤ T*(a^2+b^2) := by
      apply e.trans
      change T*(a+b)^2/2 ≤ _
      linarith only [mul_nonneg tp (sq_nonneg (a-b))]
    rcases le_total (a^2) (b^2) with j|j
    · exact Or.inl (show |tangent u t w-t| ≤ 2*T*b^2 by linarith only [m,mul_le_mul_of_nonneg_left j tp])
    exact Or.inr (show |tangent u t w-t| ≤ 2*T*a^2 by linarith only [m,mul_le_mul_of_nonneg_left j tp])
  apply (measureReal_mono inc).trans
  apply (measureReal_union_le ..).trans
  apply (add_le_add l r).trans
  change Z*β+Z*β ≤ _
  linarith only [bp]

end SelfNormalized.WildCube.Product
end
end

/-! ## Signed subsets of coordinates -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open ProjectedSandwich (factorLaw event)
def col (a : Fin n → V p) (j : Fin p) (s : ℝ) : V n := fun i => s*a i j
def sub (a : Fin n → V p) (ι : Fin k ↪ Fin p) (e : V k) : Fin n → V k :=
  fun i j => e j*a i (ι j)
def perturb (a : Fin n → V p) (t : ℝ) : Fin n → V p := fun i j => -(t/2)*(a i j)^2
structure Design (a : Fin n → V p) (A : Mat p) (κ K β : ℝ) : Prop where
  gram : Gram a A
  diag : ∀j,(A*A.transpose) j j=1
  spec : Spectral A κ K
  fo : ∑i,‖a i‖^4 ≤ β

variable {a : Fin n → V p} {A : Mat p} {t T s : ℝ}

theorem component_bound (a : Fin n → V p) (i : Fin n) (j : Fin p) {s : ℝ} (su : |s|=1) :
    |col a j s i| ≤ ‖a i‖ := by
  rw [col,abs_mul,su,one_mul]
  exact norm_le_pi_norm (a i) j

theorem Design.sq (g : Design a A κ K β) (j : Fin p) (su : |s|=1) :
    (∑i,(col a j s i)^2) = 1 := by
  simp only [col,mul_pow,←sq_abs s,su,one_pow,one_mul]
  simp only [pow_two]
  exact (g.gram j j).trans (g.diag j)

theorem Design.build (g : Design a A κ K β) (ι : Fin k ↪ Fin p) (e : V k)
    (sg : ∀j,|e j|=1) (tp : 0 ≤ t) (tu : t ≤ T) :
    ∃ R : Mat k, Frame (sub a ι e) (perturb (sub a ι e) t) R κ K T β ∧
      (factorLaw A).map (fun x j => e j*x (ι j)) = factorLaw R := by
  obtain ⟨R,gr,dg,ss,eq⟩ := certified_subface A ι e sg g.diag g.spec
  let f := sub a ι e
  have sq (j : Fin k) : ∑i,f i j^2=1 := g.sq (ι j) (sg j)
  have lim (i) : ‖f i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro j
    have b := (single_le_sum (f:=fun i=>f i j^2) (fun _ _=>sq_nonneg _) (mem_univ i)).trans_eq (sq j)
    rw [Real.norm_eq_abs];exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨R,⟨?_,dg,ss,lim,?_,?_,?_⟩,eq⟩
  · intro i j
    rw [gr,←g.gram (ι i) (ι j),Finset.mul_sum]
    exact sum_congr rfl fun l _ => by unfold sub;ring
  · have q (i) : ‖f i‖^2 ≤ ∑j,f i j^2 := by
      have b : ‖f i‖ ≤ sqrt (∑j,f i j^2) := by
        apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr;intro j
        rw [Real.norm_eq_abs]
        exact le_sqrt_of_sq_le (by rw [sq_abs];exact single_le_sum (fun l _ => sq_nonneg (f i l)) (mem_univ j))
      exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq
        (sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
    apply (sum_le_sum (fun i _=>q i)).trans
    rw [sum_comm];simp [sq]
  · apply le_trans _ g.fo
    apply sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j => component_bound a i (ι j) (sg j))) _
  intro i
  have tn := tp.trans tu
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [perturb,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ t/2),
      abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul (by linarith : t/2 ≤ T) _ (sq_nonneg _) tn
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (sub a ι e i) j) _

end SelfNormalized.WildCube.Product
end
end

/-! ## Intersections of exceedances -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open ProjectedSandwich (factorLaw event)
open scoped symmDiff
def num (a : Fin n → V p) (w : V n) : V p := fun j => ∑i, a i j*w i
def den (a : Fin n → V p) (t : ℝ) (w : V n) : V p :=
  fun j => t*sqrt (∑i,(a i j*w i)^2)
def hit (a : Fin n → V p) (t : ℝ) (I : Finset (Fin p)) (e : I → Bool) :=
  signHit (num a) (den a t) I e
def pert (a : Fin n → V k) (t s : ℝ) :=
  {w | ∀j, t < total a (perturb a t) s w j}
def eventAt (k : ℕ) (t : ℝ) : Set (V k) := event (fun _=>true) (fun _=>t)

theorem affine_mass (ν : ProbabilityMeasure ℝ) (a : Fin n → V k) (t s : ℝ) :
    (law ν a (perturb a t) s).real (eventAt k t) = (Gaussian.weights ν n).real (pert a t s) := by
  have m : MeasurableSet (eventAt k t) := by
    change MeasurableSet {x : V k | ∀i,t < x i}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  rw [law,map_measureReal_apply (total_m ..) m]
  rfl

variable {a : Fin n → V p} {A : Mat p} {t T s : ℝ}
theorem hit_eq (a : Fin n → V p) (t : ℝ) (I : Finset (Fin p)) (e : I → Bool) :
    hit a t I e = {w | ∀j,w ∈ exceed (col a (sel I j) (signs I e j)) t} := by
  rw [hit,signHit_reindex]
  ext w
  simp only [mem_setOf_eq,exceed,num,den,col]
  apply forall_congr'
  intro j
  have b : signs I e j ^ 2=1 := by rw [←sq_abs,show |signs I e j|=1 from sign_abs _,one_pow]
  simp only [mul_pow,b,one_mul,Finset.mul_sum,mul_assoc]

theorem selected_pert (a : Fin n → V p) (t : ℝ) (I : Finset (Fin p)) (e : I → Bool)
    (s : ℝ) (u : I → Bool) (z : ∀j,signs I u j=s*signs I e j) (ss : |s|=1) :
    pert (sub a (sel I) (signs I e)) t s =
      {w | ∀j, t < tangent (col a (sel I j) (signs I u j)) t w} := by
  ext w
  simp only [pert,mem_setOf_eq,total,tangent]
  apply forall_congr';intro j
  have b : s^2=1 := by rw [←sq_abs,ss,one_pow]
  simp only [row,perturb,sub,col,scalar,z,mul_pow,b,one_mul]
  apply iff_of_eq
  apply congrArg (fun x:ℝ=>t<x)
  apply sum_congr rfl;intro i _;ring

theorem hit_cost (g : Design a A κ K β) {C : ℝ}
    (est : ∀u:V n,(∑i,u i^2)=1 → (∑i,u i^4) ≤ β →
      (Gaussian.weights ν n).real (exceed u t ∆ {w | t < tangent u t w}) ≤ C*β)
    (I : Finset (Fin p)) (e u : I → Bool) (z : ∀j,signs I u j=s*signs I e j)
    (ss : |s|=1) :
    |(Gaussian.weights ν n).real (hit a t I u)-
      (law ν (sub a (sel I) (signs I e)) (perturb (sub a (sel I) (signs I e)) t) s).real
        (eventAt (Fintype.card I) t)| ≤ (Fintype.card I:ℝ)*(C*β) := by
  rw [affine_mass,selected_pert a t I e s u z ss,hit_eq]
  have e0 (j : Fin (Fintype.card I)) : |signs I u j|=1 := sign_abs _
  have v (j : Fin (Fintype.card I)) : (∑i,(col a (sel I j) (signs I u j) i)^4) ≤ β := by
    apply le_trans _ g.fo
    apply sum_le_sum
    intro i _
    simpa only [Even.pow_abs (by decide : Even 4)] using
      pow_le_pow_left₀ (abs_nonneg _) (component_bound a i (sel I j) (e0 j)) 4
  simpa only [Fintype.card_fin,mem_setOf_eq] using
    conjunction_cost (Gaussian.weights ν n)
      (fun j=>exceed (col a (sel I j) (signs I u j)) t)
      (fun j=>{w|t < tangent (col a (sel I j) (signs I u j)) t w})
      (fun j => est _ (g.sq _ (e0 j)) (v j))

end SelfNormalized.WildCube.Product
end
end

/-! ## The conditional cube probability -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalCube ShiftedInversion Cramer
variable {n p k : ℕ} {ν : ProbabilityMeasure ℝ} {B M H J y β κ K : ℝ}

open ProjectedSandwich (factorLaw event)
def conditional [NeZero p] (ν : ProbabilityMeasure ℝ) (a : Fin n → V p) (t : ℝ) :=
  (Gaussian.weights ν n).real {w | maximum .absolute (weighted a w) ≤ t}

theorem conditional_eq [NeZero p] (ν : ProbabilityMeasure ℝ) (a : Fin n → V p)
    {t : ℝ} (tp : 0≤t) :
    conditional ν a t = (Gaussian.weights ν n).real {w | ∀j,|num a w j|≤den a t w j} := by
  unfold conditional
  congr 1
  ext w
  have q := absolute_event_raw (weighted a w) zero_lt_one tp (fun i=>i)
  simpa only [trialNumerator,trialThreshold,num,den,sumN,weighted,one_pow,one_mul,mul_comm,
    mem_setOf_eq] using q

set_option maxHeartbeats 2000000 in
theorem conditional_cube (p : ℕ) [NeZero p] (h : matching ν B) (kp : 0<κ)
    (K : ℝ) {T : ℝ} (tp : 0≤T) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (a : Fin n → V p) (A : Mat p) {β : ℝ},
      0<β → Design a A κ K β → ∀ t ∈ Icc 0 T,
      |conditional ν a t - EmpiricalGaussian.diagonalCdf A true t| ≤ C*β := by
  classical
  obtain ⟨D,dp,move⟩ := move_cost h tp
  choose C pos est using fun I : Finset (Fin p) => paired_affine (Fintype.card I) h tp kp K
  let H := (p:ℝ)*D+∑I:Finset (Fin p),C I
  let N := (∑i∈Finset.range (p+1),∑I∈(Finset.univ:Finset (Fin p)).powersetCard i,
    (Fintype.card (I→Bool):ℝ))
  have Hn : 0≤H := add_nonneg (mul_nonneg (Nat.cast_nonneg p) dp.le)
    (sum_nonneg (fun j _=>(pos j).le))
  have Nn : 0≤N := sum_nonneg (fun i _=>sum_nonneg (fun j _=>Nat.cast_nonneg _))
  refine ⟨1+N*H,add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg Nn Hn),?_⟩
  rintro n a A β bp g t ⟨tl,tu⟩
  let nr := fun (I:Finset (Fin p))(e:I→Bool)=>(Gaussian.weights ν n).real (hit a t I e)
  let gr := fun (I:Finset (Fin p))(e:I→Bool)=>(factorLaw A).real (signHit id (fun _ _=>t) I e)
  have one (I:Finset (Fin p)) (e:I→Bool) :
      |(nr I e+nr I (flipSign e))/2-gr I e|≤H*β := by
    obtain ⟨R,fr,eq⟩ := g.build (sel I) (signs I e) (fun _=>sign_abs _) tl tu
    let f := sub a (sel I) (signs I e)
    let d := perturb f t
    let af (s : ℝ) := (law ν f d s).real (eventAt (Fintype.card I) t)
    have b1 := hit_cost (ν:=ν) (t:=t) g (fun u w z => move u bp w z t tl tu) I e e
      (s:=1) (by intro j;rw [one_mul]) (by norm_num)
    have b2 := hit_cost (ν:=ν) (t:=t) g (fun u w z => move u bp w z t tl tu) I e (flipSign e)
      (s:=-1) (by intro j;rw [signs_flip,neg_one_mul]) (by norm_num)
    change |nr I e-af 1| ≤ (Fintype.card I:ℝ)*(D*β) at b1
    change |nr I (flipSign e)-af (-1)| ≤ (Fintype.card I:ℝ)*(D*β) at b2
    have b3 : |(af 1+af (-1))/2-gr I e|≤C I*β := by
      unfold gr
      rw [gaussian_hit_reindex,eq]
      exact est I f d R bp fr (fun _=>true) (fun _=>t) (sum_nonneg fun _ _=>tl)
    have cp : Fintype.card I≤p := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val:I→Fin p) Subtype.val_injective
    have v := mul_le_mul_of_nonneg_right (show (Fintype.card I:ℝ)≤p by exact_mod_cast cp)
      (mul_nonneg dp.le bp.le)
    have low : C I≤∑J:Finset (Fin p),C J := single_le_sum (fun j _=>(pos j).le) (mem_univ I)
    have u := mul_le_mul_of_nonneg_right low bp.le
    rw [abs_le] at b1 b2 b3 ⊢
    unfold H
    constructor <;> linarith only [b1.1,b1.2,b2.1,b2.2,b3.1,b3.2,u,v]
  have paired (I:Finset (Fin p)) (e:I→Bool) :
      |(nr I e+nr I (flipSign e))/2-(gr I e+gr I (flipSign e))/2|≤H*β := by
    have f := one I e
    have g' := one I (flipSign e)
    rw [flip_twice] at g'
    exact paired_abs_transfer _ _ _ _ _ _ f g' (by simp)
  have main := fitted_cube_synthesis (Gaussian.weights ν n) (factorLaw A)
    (num a) (den a t) id (fun _ _=>t) (by unfold num;fun_prop) (by unfold den;fun_prop)
    measurable_id measurable_const (fun _ _=>mul_nonneg tl (sqrt_nonneg _)) (fun _ _=>tl)
    (mul_nonneg Hn bp.le) paired
  rw [conditional_eq ν a tl,←cube_gaussian_level]
  apply main.trans
  change N*(H*β)≤(1+N*H)*β
  linarith only [bp]

end SelfNormalized.WildCube.Product
end
end

/-! ## Centering and empirical normalization -/

section
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.WildCube.Product
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalRankEvents EmpiricalMoments EmpiricalCube
open EmpiricalTwoBands EmpiricalFrequency TrueBoundedComponent PolynomialBandShift CubeDensityChart EmpiricalGaussian
variable {p k n:ℕ}[NeZero p][NeZero n]


open EmpiricalReservoir Manuscript
def normRows (x:Rows n p) : Rows n p := fun i => (sqrt (n:ℝ))⁻¹ • cubeRows x i

omit [NeZero p] in
theorem normDesign (x:Rows n p){κ Λ : ℝ}
    (kp:0<κ)(avg:‖fittedMean x‖≤1)(floor:∀j,0 < inSample x j j)
    (scale:∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2)
    (sp:spectralBounds (standardizedFitted x (varianceScale x)) κ Λ) :
    Design (normRows x) (sampleFactor x) κ Λ (cubePrice x) := by
  let Q:=standardizedFitted x (varianceScale x)
  let h:=(sqrt (n:ℝ))⁻¹
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have ns:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have h2:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  have h4:(n:ℝ)*h^4=(n:ℝ)⁻¹:=by rw [show h^4=h^2*h^2 by ring,←mul_assoc,ns,one_mul,h2]
  have sc(j):|varianceScale x j|≤2:=by rw [abs_of_nonneg (by linarith only [(scale j).1])];exact (scale j).2
  have std:=standardizedFitted_std x floor
  have fac:(sampleFactor x)*(sampleFactor x).transpose=correl Q:=by rw [show correl Q=_ from normalized_cov x];exact factor_corr x kp sp
  have gram(i j): (∫s,cubeRows x s i*cubeRows x s j ∂indexLaw n)=correl Q i j:=by
    change _=∫y,y i*y j ∂(indexLaw n).map (cubeRows x)
    exact (integral_map (measurable_of_finite (cubeRows x)).aemeasurable ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable).symm
  have cabs(i):‖cubeRows x i‖≤2*(‖x i‖+1):=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro j
    have id:centered x i j=x i j-fittedMean x j:=by dsimp only [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
    change |varianceScale x j*centered x i j|≤_
    rw [abs_mul,id];apply mul_le_mul (sc _) _ (abs_nonneg _) (by norm_num)
    exact (abs_sub ..).trans (add_le_add (abs_coord _ _) ((abs_coord _ _).trans avg))
  have r4(i):cubeRadius x i^4≤625*(1+‖x i‖^4):=by
    have a:cubeRadius x i≤3+2*‖x i‖:=by dsimp only [cubeRadius];linarith only [cabs i]
    have nn:0≤cubeRadius x i:=by dsimp only [cubeRadius];positivity
    by_cases g:1≤‖x i‖
    · have e:cubeRadius x i≤5*‖x i‖:=by linarith only [a,g]
      have w:=pow_le_pow_left₀ nn e 4;rw [mul_pow] at w;nlinarith only [w]
    · have e:cubeRadius x i≤5:=by linarith only [a,lt_of_not_ge g]
      nlinarith only [pow_le_pow_left₀ nn e 4,pow_nonneg (norm_nonneg (x i)) 4]

  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [fac,←gram,index_real]
    unfold markFrac
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    change h*cubeRows x l i*(h*cubeRows x l j)=_
    rw [←h2]
    ring
  · rw [fac];exact fun j=>(std j).2
  · unfold Spectral
    rw [fac]
    exact scatter_cov_spectrum _ sp
  · have r (i : Fin n) : ‖normRows x i‖^4 ≤ h^4*(625*(1+‖x i‖^4)) := by
      change ‖h • cubeRows x i‖^4 ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖cubeRows x i‖≤cubeRadius x i by
        unfold cubeRadius;linarith) 4).trans (r4 i)
    apply (sum_le_sum (fun i _ => r i)).trans
    rw [←Finset.mul_sum,←Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,cubePrice]
    have h42 : h^4=(n:ℝ)⁻¹*(n:ℝ)⁻¹ := by rw [←h2];ring
    linarith only [h4,congrArg (fun y:ℝ=> y*(∑i,‖x i‖^4)) h42]

theorem normConditional (x:Rows n p)(ν : ProbabilityMeasure ℝ)(t:ℝ)
    (scale:∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2) :
    conditional ν (normRows x) t = conditional ν (centered x) t := by
  let a := fun j => (sqrt (n:ℝ))⁻¹*varianceScale x j
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ap : ∀j,0<a j := fun j => mul_pos (inv_pos.mpr (sqrt_pos.mpr np))
    (lt_of_lt_of_le (by norm_num) (scale j).1)
  have q (w:V n) : weighted (normRows x) w = scaleArray a (weighted (centered x) w) := by
    funext i j
    simp only [normRows,weighted,scaleArray,coordinateScale,cubeRows,units,a,Pi.smul_apply,smul_eq_mul]
    ring
  unfold conditional
  simp only [q,scaled_maximum a ap]
end SelfNormalized.WildCube.Product
end
end

/-! ## Inverting the actual wild CDF -/

section
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.WildEndpoint
open EmpiricalCube
open Experiments Specification EmpiricalGaussian EmpiricalRankEvents
open EmpiricalMoments CubeDensityChart EmpiricalTwoBands EmpiricalReservoir OrdinaryCLT
open PolynomialBandShift (Frame)


variable (ν : ProbabilityMeasure ℝ)
theorem actual_table_radius (p:ℕ){η κ K:ℝ}(ep:0<η)(eu:η≤1/2)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1))(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ),
    (∀j,(A*A.transpose) j j=1)→spectrum (A*A.transpose) κ K→
    ∀{a ε:ℝ},a∈Icc η (1-η)→0<ε→a-2*ε∈Icc η (1-η)→a+2*ε∈Icc η (1-η)→
    (∀z∈({a-2*ε,a+2*ε}:Set ℝ),
      let r:=factorRadius A z
      |wild ν x {y|maximum .absolute y≤r}-diagonalCdf A true r|≤ε)→
    |cutoff (wild ν) .absolute x a-factorRadius A a|≤C*ε:=by
  obtain ⟨C,cp,crit⟩:=corr_critical p true ep eu kp Kp
  refine ⟨2*C,by positivity,?_⟩
  intro n _ x A diag spec a ε ac en low high fit
  let F:=fun r:ℝ=>wild ν x {y|maximum .absolute y≤r}
  let q:=factorRadius A
  have one(z:ℝ)(zc:z∈Icc η (1-η)):
      diagonalCdf A true (q z)=z ∧ |q z-q a|≤C*|z-a|:=by
    have h:=crit A A diag diag spec spec 0 (by norm_num) (by intros;simp) z zc a ac
    simpa only [critical_absolute,add_zero,q] using h
  have emp(z:ℝ)(t:z∈({a-2*ε,a+2*ε}:Set ℝ))(zc:z∈Icc η (1-η)):
      |F (q z)-z|≤ε:=by
    have h:=fit z t
    change |_-diagonalCdf A true (q z)|≤ε at h;rw [(one z zc).1] at h;exact h
  let L:=q (a-2*ε);let U:=q (a+2*ε)
  have l:F L<a:=by have v:=(abs_le.mp (emp _ (by simp) low)).2;dsimp [L];linarith only [v,en]
  have u:a≤F U:=by have v:=(abs_le.mp (emp _ (by simp) high)).1;dsimp [U];linarith only [v,en]
  have mono:Monotone F:=by
    intro s t st
    change WildCube.Product.conditional ν (centered x) s ≤ WildCube.Product.conditional ν (centered x) t
    exact measureReal_mono (fun _ h=>le_trans h st)
  have bracket:=Rank.quantile_between F mono l u
  change L≤cutoff (wild ν) .absolute x a ∧ cutoff (wild ν) .absolute x a≤U at bracket
  have qL:= (one _ low).2;have qU:=(one _ high).2
  have diff1: |a-2*ε-a| =2*ε:=by rw [show a-2*ε-a= -(2*ε) by ring,abs_neg,abs_of_pos (by positivity)]
  have diff2:|a+2*ε-a|=2*ε:=by rw [add_sub_cancel_left,abs_of_pos (by positivity)]
  rw [diff1] at qL;rw [diff2] at qU
  rw [abs_le] at qL qU ⊢
  change L-q a≥_ ∧ L-q a≤_ at qL;change U-q a≥_ ∧ U-q a≤_ at qU
  change -(2*C*ε)≤cutoff (wild ν) .absolute x a-q a ∧ _
  constructor <;>linarith only [bracket.1,bracket.2,qL.1,qU.2]

theorem conditional_cube_cdf_cutoff (p:ℕ){η κ K:ℝ}
    (ep:0<η)(el:η≤1/2)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1)),
    (∀i,1/4 ≤ inSample x i i)→(∀i,1/2≤varianceScale x i)→
    ‖fittedMean x‖≤1→spectralBounds (standardizedFitted x (varianceScale x)) κ K→
    ∀{ε:ℝ},0<ε→ε≤η/4→
    (∀t∈Icc 0 (sqrt (((p+1:ℕ):ℝ)/(η/2))),|wild ν x
       {y|maximum .absolute y≤t}-diagonalCdf (sampleFactor x) true t|≤ε)→
    ∀a∈Icc η (1-η),∀j,|cutoff (wild ν) .absolute x a*sqrt (sampleRawGram x j j)-
       fittedGaussianFace j (sampleRawGram x,fittedMean x,a)|≤C*ε:=by
  let e:=η/2
  have e0:0<e:=half_pos ep
  have e1:e≤1/2:=by dsimp only [e];linarith only [el]
  obtain ⟨V,vp,quant⟩:=actual_table_radius ν p e0 e1 kp Kp
  refine ⟨3*V,by positivity,?_⟩
  intro n inst x floor scale avg sp ε εp small raw a ac j
  let A:=sampleFactor x
  have pos(i):0 < inSample x i i:=lt_of_lt_of_le (by norm_num:0<(1/4:ℝ)) (floor i)
  have sv:=standardizedFitted_std x pos
  have cv:A*A.transpose=Matrix.of (corrEntries (inSample x)):=factor_corr x kp sp
  have cg:A*A.transpose=correl (standardizedFitted x (varianceScale x)):=by rw [normalized_cov];exact cv
  have dA:∀j,(A*A.transpose) j j=1:=by rw [cg];exact fun j=>(sv j).2
  have spA:spectrum (A*A.transpose) κ K:=by rw [cg];exact scatter_cov_spectrum _ sp
  have al:a∈Icc e (1-e):=by constructor <;>dsimp only [e] <;>linarith only [ac.1,ac.2,ep]
  have zl:a-2*ε∈Icc e (1-e):=by constructor <;>dsimp only [e] <;>linarith only [ac.1,ac.2,εp,small,ep]
  have zh:a+2*ε∈Icc e (1-e):=by constructor <;>dsimp only [e] <;>linarith only [ac.1,ac.2,εp,small,ep]
  have cdf(z:ℝ)(zI:z∈Icc e (1-e)):
      |wild ν x {y|maximum .absolute y≤factorRadius A z}-
        diagonalCdf A true (factorRadius A z)|≤ε:=by
    obtain ⟨_,nn,ub,_⟩:=gaussian_cube_level A dA e0 (e0.trans_le zI.1) zI.2
    exact raw _ ⟨nn,ub⟩
  have qe:=quant x A dA spA al εp zl zh (fun z hz=>cdf z (by simp only [mem_insert_iff,mem_singleton_iff] at hz;rcases hz with rfl|rfl;exact zl;exact zh))
  have radius:scatterRadius (p+1) (inSample x,a)=factorRadius A a:=
    (scatter_smooth_gaussian p 1 (by decide) A _ pos cv kp Kp ep (ep.trans_le ac.1) ac.2 spA).2
  have cen:=sample_centering x a
  have dj:=congrFun (congrFun cen j) j
  change sampleRawGram x j j-fittedMean x j*fittedMean x j=inSample x j j at dj
  have mag:|fittedMean x j|≤1:=(OrdinaryCLT.abs_coord _ _).trans avg
  have up:sqrt (inSample x j j)≤2:=by
    have h:=scale j;change 1/2≤(sqrt (inSample x j j))⁻¹ at h
    rw [inv_eq_one_div,le_div_iff₀ (sqrt_pos.mpr (pos j))] at h;linarith
  have square:inSample x j j≤4:=by
    have q:=pow_le_pow_left₀ (sqrt_nonneg _) up 2;rw [sq_sqrt (pos j).le] at q;norm_num at q;exact q
  have ub:sqrt (sampleRawGram x j j)≤3:=by
    apply (sqrt_le_iff).2;refine ⟨by norm_num,?_⟩
    nlinarith only [dj,square,sq_le_sq' (abs_le.mp mag).1 (abs_le.mp mag).2]
  unfold fittedGaussianFace
  rw [cen,radius,show cutoff (wild ν) .absolute x a*sqrt (sampleRawGram x j j)-
      sqrt (sampleRawGram x j j)*factorRadius A a=(cutoff (wild ν) .absolute x a-factorRadius A a)*sqrt (sampleRawGram x j j) by ring,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul qe ub (sqrt_nonneg _) (mul_nonneg vp.le εp.le)).trans_eq (by ring)

end SelfNormalized.WildEndpoint
end
end

/-! ## Joint coverage on bounded populations -/

section
open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildEndpoint
open EmpiricalCube
open Experiments Specification EmpiricalRankEvents EmpiricalReservoir EmpiricalEndpoint
open EmpiricalMoments CubeDensityChart ShiftedInversion PolynomialBandShift


variable (ν : ProbabilityMeasure ℝ)

theorem cutoff_pos {p n:ℕ} [NeZero p] (x:Rows n p) {a:ℝ} (ap:0<a) :
    0 ≤ cutoff (wild ν) .absolute x a := by
  apply Real.sInf_nonneg
  intro t ht
  by_contra! ht'
  have q : {w : Vec n | maximum .absolute (weighted (centered x) w) ≤ t} = ∅ := by
    apply Set.eq_empty_of_subset_empty
    intro w hw
    have b := (maximum_le_iff .absolute _ t).mp hw (Classical.arbitrary (Fin p))
    exact (not_lt_of_ge ((abs_nonneg _).trans b)) ht'
  change a ≤ (WildCube.Gaussian.weights ν n).real {w | maximum .absolute (weighted (centered x) w) ≤ t} at ht
  rw [q,measureReal_empty] at ht
  exact not_le.mpr ap ht

theorem measured_data_faces {Ω:Type*}[MeasurableSpace Ω]{p n:ℕ}[NeZero p]
    (X:Ω→Vec p)(m:Measurable X){a:ℝ}(ap:0<a)(au:a<1):
    Measurable (fun z:Fin n→Ω=>fun j=>cutoff (wild ν) .absolute (fun i=>X (z i)) a*
       sqrt (sampleRawGram (fun i=>X (z i)) j j)):=by
  let v: (Fin n→Ω)→Rows n p:=fun z i=>X (z i)
  have vm:Measurable v:=measurable_pi_lambda _ (fun i=>m.comp (measurable_pi_apply i))
  have cv:Measurable (fun z:Fin n→Ω=>cutoff (wild ν) .absolute (v z) a):=
    (WildCube.fitted_measurable ν ap au).comp vm
  apply measurable_pi_lambda;intro j
  have xm(i:Fin n):Measurable (fun z:Fin n→Ω=>X (z i) j):=((measurable_pi_apply j).comp m).comp (measurable_pi_apply i)
  have vv:Measurable (fun z:Fin n→Ω=>sqrt ((n:ℝ)⁻¹*∑i,X (z i) j*X (z i) j)):=
    ((Finset.measurable_sum _ (fun i _=>(xm i).mul (xm i))).const_mul _).sqrt
  exact cv.mul vv

set_option maxHeartbeats 1800000 in
theorem bounded_abs_wild_endpoint {B:ℝ} (weights:matching ν B) (p:ℕ){η M κ K b ρ D:ℝ}
    (ep:0<η)(el:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0<D):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](Q:RowLaw (p+1)),standardRows Q→momentBound Q 4 M→spectralBounds Q κ K→
      liftGap Q 2 b ρ→(∀ᵐx ∂(Q:Measure (Vec (p+1))),‖x‖≤D*sqrt n)→
      ∀a∈Icc η (1-η),|coverage Q (wildSingle (n:=n) ν .absolute) a-a|≤C/(n:ℝ):=by
  classical
  obtain ⟨q,⟨F⟩⟩:=frame_exists (p+1) 2
  let T:=sqrt (((p+1:ℕ):ℝ)/(η/2))
  obtain ⟨E,Ep,fit⟩ := fit_four_regular (p:=p+1) (Λ:=K) mp kp
  obtain ⟨H,Hp,cdf⟩ := WildCube.Product.conditional_cube (p+1) weights (half_pos kp)
    (K+κ/2) (show 0≤T from sqrt_nonneg _)
  obtain ⟨J,Jp,cut⟩:=conditional_cube_cdf_cutoff ν p ep el (half_pos kp) (add_pos Kp (half_pos kp))
  let ZC:=E+8*H*625/η
  let wC:=J*H*625
  let C₀:=ZC+wC
  have Z0:0≤ZC:=by dsimp only [ZC];positivity
  have w0:0≤wC:=by dsimp only [wC];positivity
  have c0:0≤C₀:=add_nonneg Z0 w0
  obtain ⟨V,Vp,physical⟩:=guarded_cube_coverage p kp Kp ep (by positivity:(0:ℝ)≤1+D)
    (by positivity:(0:ℝ)≤2+2*((p+1:ℕ):ℝ)) zero_le_one bp r0 r1 c0
  obtain ⟨N,large⟩:=eventually_atTop.1 physical
  let C:=1+(N:ℝ)+V*8*(1+((p+1:ℕ):ℝ)*M)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro n inst Q std mom spec gap cap a ac
  let μ:Measure (Vec (p+1)):=Q
  let P:=Measure.pi (fun _:Fin n=>μ)
  letI:IsProbabilityMeasure μ:=Q.2
  letI:IsProbabilityMeasure P:=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ap:0<a:=ep.trans_le ac.1
  have a1:a<1:=by linarith only [ep,ac.2]
  by_cases nN:N≤n
  swap
  · have ev:0≤coverage Q (wildSingle (n:=n) ν .absolute) a ∧ coverage Q (wildSingle (n:=n) ν .absolute) a≤1:=
      ⟨measureReal_nonneg,measureReal_le_one⟩
    have one:|coverage Q (wildSingle (n:=n) ν .absolute) a-a|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
    apply one.trans;rw [le_div_iff₀ np,one_mul]
    have lt:(n:ℝ)≤N:=by exact_mod_cast le_of_lt (lt_of_not_ge nN)
    have w:0≤V*8*(1+((p+1:ℕ):ℝ)*M):=by positivity
    dsimp only [C];linarith
  let h:=(sqrt (n:ℝ))⁻¹;have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hsq:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  let X:=capRow (p:=p+1) (D*sqrt n);let r:=fun x=>1+‖X x‖
  let data:=fun z:Rows n (p+1)=>fun i=>X (z i)
  obtain ⟨A,β,_,_,βb,_,model⟩:=true_quartic_model Q dp.le kp bp.le F std mom spec gap cap
  change RawTrialModel (n:=n) μ X r A F (1+D) (2+2*((p+1:ℕ):ℝ)) 1 b ρ κ K β at model
  obtain ⟨Z,zb,good⟩:=fit n Q std mom spec
  let B₁:={z:Rows n (p+1)|η/4≤H*625*fourthWidth h r z}
  let bad:=data ⁻¹' Z ∪ B₁
  have ae:data=ᵐ[P]id:=canonical_array_ae Q D cap
  have pb:P.real (data ⁻¹' Z)=P.real Z:=by
    apply measureReal_congr;filter_upwards [ae] with z az;change (data z∈Z)=(z∈Z);rw [az];rfl
  have β0:0≤β:=(inv_nonneg.mpr np.le).trans model.positive
  have bB:P.real bad≤C₀*β:=by
    have orig:P.real (data ⁻¹' Z)≤E*β:=by
      rw [pb];exact zb.trans (by rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left model.positive Ep.le)
    have price:P.real B₁≤(8*H*625/η)*β:=model_large_price μ X r A F Hp ep model
    apply (measureReal_union_le ..).trans ((add_le_add orig price).trans _)
    change E*β+(8*H*625/η)*β≤((E+8*H*625/η)+wC)*β
    nlinarith only [mul_nonneg w0 β0]
  let G:=fun z:Rows n (p+1)=>fun j=>cutoff (wild ν) .absolute (data z) a*sqrt (sampleRawGram (data z) j j)
  have Gm:Measurable G:=measured_data_faces ν X model.xm ap a1
  have Gp(z:Rows n (p+1))(j):0≤G z j:=mul_nonneg (cutoff_pos ν _ ap) (sqrt_nonneg _)
  have raw(z:Rows n (p+1)):fullScatter h X z=sampleRawGram (data z):=by
    funext i j;change h^2*_=(n:ℝ)⁻¹*_;rw [hsq]
  have mean(z:Rows n (p+1)):fullMean h X z=fittedMean (data z):=by
    funext j;unfold fullMean fittedMean;rw [hsq];simp [data,Finset.sum_apply,smul_eq_mul]
  have err(z:Rows n (p+1))(ez:z∉bad)(j:Fin (p+1)):
      |G z j-fittedGaussianFace j (fullScatter h X z,fullMean h X z,a)|≤C₀*fourthWidth h r z:=by
    have w:=good (data z) (fun hz=>ez (Or.inl hz))
    have lower:H*cubePrice (data z)≤H*625*fourthWidth h r z:=by
      rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ Hp.le
      exact full_price_bound X r (fun z=>(model.envelope z).2.2) z
    have small:H*cubePrice (data z)≤η/4:=lower.trans (le_of_lt (lt_of_not_ge (fun hz=>ez (Or.inr hz))))
    have pp:0<cubePrice (data z):=by unfold cubePrice;positivity
    have design := WildCube.Product.normDesign (data z) (half_pos kp) w.1
      (fun i=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (w.2.1 i)) w.2.2.1 w.2.2.2.1
    have est := cdf _ _ pp design
    simp_rw [WildCube.Product.normConditional _ ν _ w.2.2.1] at est
    have g:=cut (data z) w.2.1 (fun j=>(w.2.2.1 j).1) w.1 w.2.2.2.1 (mul_pos Hp pp) small est a ac j
    rw [raw,mean];apply g.trans
    have W0:0≤fourthWidth h r z:=by unfold fourthWidth;positivity
    have z₁:=mul_le_mul_of_nonneg_left lower Jp.le
    change J*(H*cubePrice (data z))≤(ZC+J*H*625)*fourthWidth h r z
    nlinarith only [z₁,mul_nonneg Z0 W0]
  have rawres:=large n nN μ X r A F ac model G bad Gm Gp bB err
  have eqv(z:Rows n (p+1)):
      (∀j,|trialNumerator h X z j|≤G z j)↔wildSingle ν .absolute (data z) a:=by
    change _↔maximum .absolute (data z)≤cutoff (wild ν) .absolute (data z) a
    rw [absolute_event_raw X hp (cutoff_pos ν _ ap) z]
    apply forall_congr';intro j
    change _≤_*sqrt ((n:ℝ)⁻¹*∑i,X (z i) j*X (z i) j)↔_≤_*sqrt (h^2*∑i,(X (z i) j)^2)
    simp only [hsq,pow_two]
  have law:P.real {z|∀j,|trialNumerator h X z j|≤G z j}=coverage Q (wildSingle (n:=n) ν .absolute) a:=by
    apply measureReal_congr
    filter_upwards [ae] with z az
    change (∀j,|trialNumerator h X z j|≤G z j)=(wildSingle ν .absolute z a)
    apply propext;simpa only [az,id_eq] using eqv z
  rw [law] at rawres
  apply rawres.trans ((mul_le_mul_of_nonneg_left βb Vp.le).trans _)
  rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ np.le
  dsimp only [C];nlinarith only [Nat.cast_nonneg (α:=ℝ) N]


end SelfNormalized.WildEndpoint
end
end

/-! ## Centered truncation and rescaling -/

section
open MeasureTheory Real Finset Set Filter
open scoped BigOperators Matrix ENNReal
noncomputable section
namespace SelfNormalized.WildEndpoint
open Experiments Specification EmpiricalRankEvents EmpiricalEndpoint
variable (ν : ProbabilityMeasure ℝ)

theorem common_bounded_parent {p:ℕ} [NeZero p] (P:RowLaw p) {q M u:ℝ} (hq:1≤q)
    (std:standardRows P) (mom:momentBound P q M) (hu:0<u) (budget:1+(p:ℝ)*M≤u^q) :
    ∃ Q:RowLaw p,
      (∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 ∧ (∀ᵐ x ∂(Q:Measure (Vec p)),‖x‖≤u) ∧
      (∀ (n:ℕ) [NeZero n]  {η a:ℝ}, 0<η → η≤1/2 → a∈Icc η (1-η) →
        |coverage P (wildSingle (n:=n) ν .absolute) a-coverage Q (wildSingle (n:=n) ν .absolute) a| ≤
          2*(n:ℝ)*((1+(p:ℝ)*M)/u^q)) ∧
      (∀f:Vec p→ℂ, Measurable f → (∀x,‖f x‖≤1) →
        ‖(∫x,f x ∂(Q:Measure (Vec p)))-(∫x,f x ∂(P:Measure (Vec p)))‖≤4*((1+(p:ℝ)*M)/u^q)) ∧
      (∀v:ℝ, 0<v → v≤q → ∀f:Vec p→ℝ, Measurable f → (∀x,|f x|≤‖x‖^v) →
        |(∫x,f x ∂(Q:Measure (Vec p)))-(∫x,f x ∂(P:Measure (Vec p)))| ≤ 3*(1+(p:ℝ)*M)*u^(v-q)) := by
  let μ:Measure (Vec p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  obtain ⟨hQ,mQ⟩:=norm_moment P (zero_le_one.trans hq) mom
  let d:=(1+(∫x:Vec p,‖x‖^q ∂μ))/u^q
  have den:=Real.rpow_pos_of_pos hu q
  have cost:d≤(1+(p:ℝ)*M)/u^q := div_le_div_of_nonneg_right (by dsimp [μ];linarith) den.le
  have cap:d≤1 := cost.trans ((div_le_one den).2 budget)
  have ii:Integrable (fun x:Vec p=>x) μ:=by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add hQ).mono' measurable_id.aestronglyMeasurable
    filter_upwards with x
    change ‖x‖≤1+‖x‖^q
    by_cases lo:‖x‖≤1
    · linarith [Real.rpow_nonneg (norm_nonneg x) q]
    · have e:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge lo) hq
      rw [Real.rpow_one] at e;linarith
  have mean:(∫x:Vec p,x ∂μ)=0:=by
    ext i
    have e:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>ℝ) i).integral_comp_comm ii
    exact e.symm.trans (std i).1
  let J:=CenteredTruncation.coupling μ u q
  haveI : IsProbabilityMeasure J := CenteredTruncation.coupling_probability μ hu cap
  let Q:RowLaw p:=⟨J.map Prod.snd,isProbabilityMeasure_map measurable_snd.aemeasurable⟩
  have left:J.map Prod.fst=μ:=CenteredTruncation.first_marginal μ hu cap
  have bad:J.real {z|z.1≠z.2}≤2*d:=CenteredTruncation.mismatch μ hu (by linarith) cap hQ
  refine ⟨Q,CenteredTruncation.centered μ hu cap,CenteredTruncation.bounded μ hu hq cap ii mean hQ,?_,?_,?_⟩
  · intro n _ η a ep _ ha
    have ap:=ep.trans_le ha.1
    have au:a<1:=by linarith [ha.2]
    let A:Set (Rows n p):={x|wildSingle ν .absolute x a}
    have ma:MeasurableSet A:=WildCube.accept_measurable ν ap au
    have h:=CenteredTruncation.product_event_comparison J n A ma
    rw [left] at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (bad.trans (mul_le_mul_of_nonneg_left cost (by norm_num))) (Nat.cast_nonneg n)])
  · intro f mf b
    have h:=phase_coupling J f mf b
    rw [left] at h
    exact h.trans (by nlinarith only [bad,cost])
  · intro v vp vq f mf b
    exact (CenteredTruncation.moment_comparison μ hu hq vp vq cap ii mean hQ f mf b).trans
      (mul_le_mul_of_nonneg_right (by linarith only [mQ]) (Real.rpow_nonneg hu.le _))

theorem truncated_class {p:ℕ} [NeZero p] (P:RowLaw p) {q M u κ K:ℝ} (hq:2≤q)
    (std:standardRows P) (mom:momentBound P q M) (spec:spectralBounds P κ K)
    (hu:0<u) (budget:1+(p:ℝ)*M≤u^q) :
    let B:=1+(p:ℝ)*M
    let e:=3*B*u^(2-q)
    ∃ Q:RowLaw p,
      (∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 ∧ (∀ᵐ x ∂(Q:Measure (Vec p)),‖x‖≤u) ∧
      momentBound Q q (M+3*B) ∧ spectralBounds Q (κ-p*e) (K+p*e) ∧
      (∀d b ρ,liftGap P d b ρ → liftGap Q d b (ρ+4*(B/u^q))) ∧
      (∀ (n:ℕ) [NeZero n]  {η a:ℝ}, 0<η → η≤1/2 → a∈Icc η (1-η) →
        |coverage P (wildSingle (n:=n) ν .absolute) a-coverage Q (wildSingle (n:=n) ν .absolute) a|≤2*(n:ℝ)*(B/u^q)) := by
  intro B e
  obtain ⟨Q,mean,supp,cov,phase,cmp⟩:=common_bounded_parent ν P (by linarith) std mom hu budget
  have pos:0≤q:=by linarith
  have bound (x:Vec p) (i:Fin p): |x i|≤‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  refine ⟨Q,mean,supp,?_,?_,?_,cov⟩
  · intro i
    have m:Measurable (fun x:Vec p=>|x i|^q):=(measurable_pi_apply i).abs.pow_const q
    have d (x:Vec p):abs (|x i|^q)≤‖x‖^q:= by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)];exact Real.rpow_le_rpow (abs_nonneg _) (bound x i) pos
    have hi:Integrable (fun x:Vec p=>|x i|^q) (Q:Measure (Vec p)):=by
      apply (integrable_const (μ:=(Q:Measure (Vec p))) (u^q)).mono' m.aestronglyMeasurable
      filter_upwards [supp] with x hx
      exact (d x).trans (Real.rpow_le_rpow (norm_nonneg _) hx pos)
    have err:=cmp q (by linarith) le_rfl _ m d
    rw [sub_self,Real.rpow_zero,mul_one] at err
    exact ⟨hi,by dsimp [B];linarith [le_abs_self ((∫x:Vec p,|x i|^q ∂(Q:Measure (Vec p)))-(∫x:Vec p,|x i|^q ∂(P:Measure (Vec p)))),(mom i).2]⟩
  · apply spectral_perturb P Q spec
    intro i j
    apply cmp 2 (by norm_num) hq (fun x=>x i*x j) (by fun_prop)
    intro x
    rw [abs_mul,Real.rpow_two,pow_two]
    exact mul_le_mul (bound x i) (bound x j) (abs_nonneg _) (norm_nonneg _)
  · intro d b ρ gap t ht
    let f (x:Vec p):=Complex.exp (Complex.I*((∑e∈liftIndices p d,t e*(∏j,(x j)^(e j:ℕ))):ℝ))
    have mf : Measurable f:=by dsimp only [f];fun_prop
    have nf (x:Vec p):‖f x‖≤1:=by unfold f;rw [mul_comm Complex.I];exact (Complex.norm_exp_ofReal_mul_I _).le
    have h:=phase f mf nf
    have base:‖∫x,f x ∂(P:Measure (Vec p))‖≤ρ:=gap t ht
    have t1 := norm_add_le ((∫x,f x ∂(Q:Measure (Vec p)))-(∫x,f x ∂(P:Measure (Vec p)))) (∫x,f x ∂(P:Measure (Vec p)))
    rw [sub_add_cancel] at t1
    exact t1.trans (by linarith [h,base])

theorem bounded_parent_at_sqrt {p n:ℕ} [NeZero p] [NeZero n] (P:RowLaw p) {q M κ K:ℝ}
    (hq:2≤q)(std:standardRows P)(mom:momentBound P q M)(sp:spectralBounds P κ K)
    (budget:1+(p:ℝ)*M≤(n:ℝ)^(q/2)) :
    let B:=1+(p:ℝ)*M
    let r:=(n:ℝ)^((q-2)/2)
    ∃Q:RowLaw p,
      (∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 ∧ (∀ᵐ x ∂(Q:Measure (Vec p)),‖x‖≤Real.sqrt n) ∧
      momentBound Q q (M+3*B) ∧ spectralBounds Q (κ-p*(3*B/r)) (K+p*(3*B/r)) ∧
      (∀d b ρ,liftGap P d b ρ → liftGap Q d b (ρ+4*(B/(n:ℝ)^(q/2)))) ∧
      (∀{η a:ℝ},0<η → η≤1/2 → a∈Icc η (1-η) →
        |coverage P (wildSingle (n:=n) ν .absolute) a-coverage Q (wildSingle (n:=n) ν .absolute) a|≤2*B/r) := by
  intro B r
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have sq(x:ℝ):(Real.sqrt (n:ℝ))^x=(n:ℝ)^(x/2):=by rw [Real.sqrt_eq_rpow,←Real.rpow_mul np.le];congr 1;ring
  have d : (Real.sqrt (n:ℝ))^(2-q)=r⁻¹:=by
    rw [sq,show (2-q)/2= -((q-2)/2) by ring,Real.rpow_neg np.le]
  obtain ⟨Q,mean,supp,ms,ss,gap,cover⟩:=truncated_class ν P hq std mom sp (Real.sqrt_pos.mpr np) (by rw [sq];exact budget)
  have inv:(n:ℝ)^(q/2)=(n:ℝ)*r :=by
    dsimp only [r]
    calc _=(n:ℝ)^(1+((q-2)/2)):=by congr 1;ring
         _=_:=by rw [Real.rpow_add np,Real.rpow_one]
  refine ⟨Q,mean,supp,ms,?_,?_,?_⟩
  · simpa only [d,div_eq_mul_inv,B] using ss
  · simpa only [sq,B] using gap
  · intro η a ep eh ha
    have h:=cover n ep eh ha
    rw [sq,inv] at h
    apply h.trans_eq
    change 2*(n:ℝ)*(B/((n:ℝ)*r))=2*B/r
    have rp:0<r:=Real.rpow_pos_of_pos np _
    field_simp
    ring


theorem quartic_parent_transfer (p:ℕ)[NeZero p](s:ℕ){M κ K b ρ:ℝ}
    (mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(gap1:ρ<1):
    ∃N:ℕ,∃D U k L b' ρ':ℝ,0<D ∧ 0≤U ∧ 0<k ∧ 0<L ∧ 0<b' ∧ ρ'<1 ∧
    ∀n:ℕ,[NeZero n]→N≤n→∀P:RowLaw p,standardRows P→momentBound P 4 M→spectralBounds P κ K→liftGap P s b ρ→
    ∃Q:RowLaw p,standardRows Q ∧ momentBound Q 4 U ∧ spectralBounds Q k L ∧ liftGap Q s b' ρ' ∧
      (∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n) ∧
      ∀{η a:ℝ},0<η→η≤1/2→a∈Icc η (1-η)→
        |coverage P (wildSingle (n:=n) ν .absolute) a-coverage Q (wildSingle (n:=n) ν .absolute) a|≤2*(1+p*M)/(n:ℝ):=by
  let B:=1+(p:ℝ)*M;let k0:=κ/2;let K0:=K+κ/2
  let d:ℝ:=(sqrt k0)⁻¹;let l:ℝ:=(sqrt K0)⁻¹
  have k0p:0<k0:=half_pos kp;have K0p:0<K0:=add_pos Kp (half_pos kp)
  have dp:0<d:=inv_pos.mpr (sqrt_pos.mpr k0p)
  have lp:0<l:=inv_pos.mpr (sqrt_pos.mpr K0p)
  have cpos:0<min 1 l:=lt_min zero_lt_one lp
  have Bp:0<B:=by dsimp only [B];positivity
  let bound:=max 1 (max B (max (6*p*B/κ) (8*B/(1-ρ))))
  obtain ⟨N,nB⟩:=exists_nat_ge bound
  refine ⟨N,d,d^4*(M+3*B),k0*l^2,K0*d^2,b/(min 1 l)^s,(1+ρ)/2,
    dp,by positivity,by positivity,by positivity,by positivity,by linarith,?_⟩
  intro n inst hn P std mom sP gP
  have nge:bound≤(n:ℝ):=nB.trans (by exact_mod_cast hn)
  have n1:1≤(n:ℝ):=(le_max_left ..).trans nge
  have np:0<(n:ℝ):=zero_lt_one.trans_le n1
  have n2:(n:ℝ)≤(n:ℝ)^2:=by nlinarith only [mul_le_mul_of_nonneg_right n1 np.le]
  have nbig:= (le_max_right ..).trans nge
  have bN:B≤n:=(le_max_left ..).trans nbig
  have nlast: max (6*p*B/κ) (8*B/(1-ρ))≤n := (le_max_right ..).trans nbig
  have cN:6*(p:ℝ)*B≤n*κ:=(div_le_iff₀ kp).mp ((le_max_left ..).trans nlast)
  have gN:8*B≤n*(1-ρ):=(div_le_iff₀ (sub_pos.mpr gap1)).mp ((le_max_right ..).trans nlast)
  have b2:B≤(n:ℝ)^(2:ℝ):=by exact (bN.trans n2).trans_eq (Real.rpow_natCast (n:ℝ) 2).symm
  obtain ⟨Q,mean,supp,mo,sp,g,cover⟩:=bounded_parent_at_sqrt (n:=n) ν P (q:=4) (by norm_num) std mom sP
    (by simpa only [show (4:ℝ)/2=2 by norm_num] using b2)
  have cost:(p:ℝ)*(3*B/(n:ℝ))≤κ/2:=by
    rw [←mul_div_assoc,div_le_iff₀ np]
    convert mul_le_mul_of_nonneg_left cN (show 0≤(1/2:ℝ) by norm_num) using 1 <;> ring
  have sQ:spectralBounds Q k0 K0:=by
    intro z;have a:=sp z
    simp only [show ((4:ℝ)-2)/2=1 by norm_num,Real.rpow_one] at a
    have zz:0≤∑i,z i^2:=sum_nonneg (fun i _=>sq_nonneg _)
    constructor
    · exact (mul_le_mul_of_nonneg_right (show k0≤κ-p*(3*B/n) by dsimp only [k0];linarith only [cost]) zz).trans a.1
    · exact a.2.trans (mul_le_mul_of_nonneg_right (show K+p*(3*B/n)≤K0 by dsimp only [K0];linarith only [cost]) zz)
  let dQ:=fun i=>(sqrt (correl Q i i))⁻¹
  obtain ⟨ranges,std2,mom2,spec2,cap,gap2⟩:=normalize_bounded_parent Q (q:=4) k0p K0p (by decide) (sqrt_nonneg _) mean supp mo sQ
  refine ⟨scaleLaw dQ Q,std2,mom2,spec2,gap2 s b ((1+ρ)/2) ?_,cap,?_⟩
  · intro v vbig
    have a:=g s b ρ gP v vbig
    apply a.trans
    change ρ+4*(B/(n:ℝ)^((4:ℝ)/2))≤(1+ρ)/2
    rw [show (4:ℝ)/2=(2:ℕ) by norm_num,Real.rpow_natCast]
    have big:=gN.trans (mul_le_mul_of_nonneg_right n2 (sub_nonneg.mpr gap1.le))
    have cr:4*B/(n:ℝ)^2≤(1-ρ)/2:=by
      rw [div_le_iff₀ (sq_pos_of_pos np)]
      convert mul_le_mul_of_nonneg_left big (show 0≤(1/2:ℝ) by norm_num) using 1 <;> ring
    rw [←mul_div_assoc];linarith only [cr]
  · intro η a ep _ ha
    have pd(i):0<dQ i:=lp.trans_le (ranges i).1
    have eq : coverage (scaleLaw dQ Q) (wildSingle (n:=n) ν .absolute) a =
        coverage Q (wildSingle (n:=n) ν .absolute) a :=
      sub_left_inj.mp (WildCube.signedError_scale ν n Q dQ pd
        (ep.trans_le ha.1) (by linarith [ha.2]))
    rw [eq]
    simpa only [show ((4:ℝ)-2)/2=1 by norm_num,Real.rpow_one] using cover ep (by linarith [ha.1,ha.2]) ha


end SelfNormalized.WildEndpoint
end
end

/-! ## Coverage for dependent coordinates under the degree-two lift gap -/

section
open MeasureTheory Real Finset Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.WildEndpoint
open Experiments Specification EmpiricalRankEvents EmpiricalEndpoint WildCube
variable {ν : ProbabilityMeasure ℝ}

/-- Fixed-dimensional ordinary single wild coverage for absolute maxima.
The joint gap here is for all monomials of degree one and two. -/
theorem fixed_lift (p:ℕ) [NeZero p] {B η M κ K b ρ:ℝ} (weights:matching ν B)
    (ep:0<η)(eh:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1) :
    ∃ C:ℝ, 0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),
      standardRows P → momentBound P 4 M → spectralBounds P κ K → liftGap P 2 b ρ →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C/(n:ℝ) := by
  have bounded (D U k L c r:ℝ) (dp:0<D) (Up:0≤U) (sp:0<k) (Lp:0<L)
      (cp:0<c) (r0:0≤r) (rl:r<1) :
      ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](Q:RowLaw p),standardRows Q→momentBound Q 4 U→spectralBounds Q k L→
      liftGap Q 2 c r→(∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n)→
      ∀a∈Icc η (1-η),|coverage Q (wildSingle (n:=n) ν .absolute) a-a|≤C/(n:ℝ) := by
    cases p with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ m => exact bounded_abs_wild_endpoint ν weights m ep eh Up sp Lp cp r0 rl dp
  obtain ⟨N,D,U,k,L,c,r,dp,Up,sp,Lp,cp,rr,parents⟩:=quartic_parent_transfer ν p 2 mp kp Kp bp r1
  have r0:0≤max 0 r:=le_max_left ..
  have rl:max 0 r<1:=max_lt zero_lt_one rr
  obtain ⟨H,Hp,R⟩:=bounded D U k L c (max 0 r) dp Up sp Lp cp r0 rl
  let C:=1+(N:ℝ)+H+2*(1+(p:ℝ)*M)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro n inst P std mom spec gap
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  have n1:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  unfold uniformError;apply csSup_le
  · exact (Set.nonempty_Icc.mpr (by linarith)).image _
  · rintro _ ⟨a,ha,rfl⟩
    by_cases large:N≤n
    · obtain ⟨Q,sQ,mQ,cQ,gQ,cap,coverageDiff⟩:=parents n large P std mom spec gap
      have g:liftGap Q 2 c (max 0 r):=fun t ht=>(gQ t ht).trans (le_max_right ..)
      have z:=R n Q sQ mQ cQ g cap a ha
      have d:=coverageDiff ep eh ha
      have tr:=abs_add_le (coverage P (wildSingle (n:=n) ν .absolute) a-coverage Q (wildSingle (n:=n) ν .absolute) a) (coverage Q (wildSingle (n:=n) ν .absolute) a-a)
      rw [sub_add_sub_cancel] at tr
      apply (tr.trans (add_le_add d z)).trans
      rw [←add_div];apply div_le_div_of_nonneg_right _ n1.le;dsimp only [C];linarith only [Nat.cast_nonneg (α:=ℝ) N]
    · have av:0≤a ∧ a≤1:=⟨ep.le.trans ha.1,by linarith [ha.2]⟩
      have ev:0≤coverage P (wildSingle (n:=n) ν .absolute) a ∧ coverage P (wildSingle (n:=n) ν .absolute) a≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
      have one:|coverage P (wildSingle (n:=n) ν .absolute) a-a|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
      apply one.trans
      rw [le_div_iff₀ n1,one_mul]
      have nn:(n:ℝ)≤N:=by exact_mod_cast (le_of_lt (lt_of_not_ge large))
      dsimp only [C];nlinarith only [nn,Hp.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) mp]

end SelfNormalized.WildEndpoint
end
end

/-! ## Dimension one under the projected gap -/

section
open MeasureTheory Real Finset Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.WildEndpoint
open Experiments Specification WildCube
variable {ν : ProbabilityMeasure ℝ}

def idx {d:ℕ}(j:Fin d):Fin 1→Fin (d+1):=fun _=>j.succ
private theorem inj {d:ℕ}:Function.Injective (@idx d):=fun _ _ h=>Fin.succ_injective _ (congrFun h 0)
private theorem indices (d:ℕ):liftIndices 1 d=Finset.univ.image idx:=by
 classical
 ext e
 constructor
 · intro h
   have h0:1≤(e 0).val:=by simpa [liftIndices,Fin.sum_univ_one] using (mem_filter.mp h).2.1
   let j:Fin d:=⟨(e 0).val-1,by have := (e 0).isLt; omega⟩
   have hj:e 0=j.succ:=Fin.ext (by dsimp [j];omega)
   apply mem_image.mpr
   refine ⟨j,mem_univ _,?_⟩
   funext i;rw [Subsingleton.elim i 0];exact hj.symm
 · intro h
   obtain ⟨j,_,rfl⟩:=mem_image.mp h
   simp [liftIndices,idx,Fin.sum_univ_one];omega

theorem scalar_lift (P:RowLaw 1) {m:ℕ} {b ρ:ℝ} (hm:1≤m)
    (g : projectedGap P m b ρ) : liftGap P 2 b ρ := by
  classical
  intro t high
  let u := fun _ : Fin 1 => t (idx (0:Fin 2))
  let v := fun _ : Fin 1 => t (idx (1:Fin 2))
  rw [indices,Finset.sum_image (fun _ _ _ _ h=>inj h),Fin.sum_univ_two] at high
  have q := g univ univ_nonempty (by simpa using hm) u v (by rw [Fin.sum_univ_one];exact high)
  simp only [Fin.sum_univ_one] at q
  rw [indices]
  have ph (x : Vec 1) :
      Complex.exp (Complex.I * ((∑ e ∈ Finset.univ.image (@idx 2), t e *
        (∏ j, (x j)^(e j : ℕ))) : ℝ)) =
        Complex.exp ((v 0:ℂ)*Complex.I) * Complex.exp (Complex.I *
          ((u 0*x 0+v 0*((x 0)^2-1):ℝ):ℂ)) := by
    rw [←Complex.exp_add,Finset.sum_image (fun _ _ _ _ h=>inj h),Fin.sum_univ_two]
    simp only [Fin.prod_univ_one]
    change Complex.exp (Complex.I * ((u 0*x 0^1+v 0*x 0^2 : ℝ) : ℂ)) = _
    congr 1
    push_cast
    ring
  simp_rw [ph]
  rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact q

/-- The exact ordinary absolute-maximum single-bootstrap bound under the
original projected gap in dimension one, with no loss of logarithms. -/
theorem scalar_coverage {B η β M κ K b ρ:ℝ} (h : Parameters ν B η β M κ K b ρ) :
    ∃ C:ℝ, 0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw 1),
      Data 1 M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C/(n:ℝ) := by
  obtain ⟨C,cp,rate⟩ := fixed_lift 1 h.weights h.eta_pos h.eta_lt.le h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_hi
  refine ⟨C,cp,?_⟩
  intro n inst P law
  have n1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have hm : 1 ≤ ⌈(1:ℝ)*(1+log n)⌉₊ := Nat.ceil_pos.mpr (by linarith [log_nonneg n1])
  exact rate n P law.std law.fourth law.spectrum (scalar_lift P hm law.gap)

end SelfNormalized.WildEndpoint
end
end

/-! ## An integrated fourth-moment bound -/

section
open MeasureTheory Real Finset Set
open scoped BigOperators Matrix ENNReal
noncomputable section
namespace SelfNormalized.WildEndpoint
open Experiments Specification EmpiricalEndpoint EmpiricalReservoir EmpiricalCube
open EmpiricalMoments EmpiricalGaussian WildCube
variable {ν : ProbabilityMeasure ℝ} {n p:ℕ} [NeZero p] [NeZero n]

theorem mean_price (P:RowLaw p) {M:ℝ} (mom:momentBound P 4 M) :
    Integrable (cubePrice (n:=n)) (sample P n) ∧
    (∫ x,cubePrice x ∂sample P n) ≤ 625*(1+p*M)/n := by
  classical
  let μ:Measure (Vec p):=P
  haveI : IsProbabilityMeasure μ:=P.2
  haveI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let f := fun x:Vec p => ‖x‖^4
  obtain ⟨fi,b⟩ : Integrable f μ ∧ (∫x, f x ∂μ) ≤ p*M := by
    simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using
      (norm_moment P (q:=4) (by norm_num) mom)
  have eval (i:Fin n):MeasurePreserving (fun x:Rows n p=>x i) (sample P n) μ := by
    constructor
    · exact measurable_pi_apply i
    · ext S hS
      rw [Measure.map_apply (measurable_pi_apply i) hS]
      change (Measure.pi (fun _:Fin n=>μ)) ((Function.eval i) ⁻¹' S)=μ S
      rw [←univ_pi_update_univ,Measure.pi_pi]
      have e(j:Fin n):μ (Function.update (fun _:Fin n=>Set.univ) i S j)=if j=i then μ S else 1:=by
        by_cases h:j=i <;> simp [h,Function.update]
      simp [e]
  have each (i:Fin n) : Integrable (fun x:Rows n p=>f (x i)) (sample P n) :=
    Integrable.comp_measurable (by rw [(eval i).map_eq];exact fi : Integrable f ((sample P n).map (fun x => x i))) (eval i).measurable
  have val (i:Fin n) : (∫x,f (x i) ∂sample P n) = ∫z,f z ∂μ := by
    exact ((integral_map (eval i).measurable.aemeasurable
      ((show Measurable f by unfold f;fun_prop).aestronglyMeasurable))).symm.trans (by
        rw [(eval i).map_eq])
  have si : Integrable (fun x:Rows n p => ∑i,f (x i)) (sample P n) :=
    integrable_finset_sum Finset.univ (fun i _=>each i)
  have su : (∫x,∑i,f (x i) ∂sample P n) = n*(∫z,f z ∂μ) := by
    rw [integral_finset_sum _ (fun i _=>each i)]
    simp [val]
  constructor
  · exact ((integrable_const (1:ℝ)).add (si.const_mul (n:ℝ)⁻¹)).const_mul _
  · change (∫ x,625*((n:ℝ)⁻¹)*(1+(n:ℝ)⁻¹*∑i,f (x i)) ∂sample P n) ≤ _
    rw [integral_const_mul,integral_add (integrable_const _) (si.const_mul _),
      integral_const_mul,su,integral_const,measureReal_univ_eq_one,one_smul,
      ←mul_assoc (n:ℝ)⁻¹,inv_mul_cancel₀ np.ne',one_mul]
    rw [show 625*(1+p*M)/n=625*((n:ℝ)⁻¹)*(1+p*M) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [b]) (by positivity)

end SelfNormalized.WildEndpoint
end
end

/-! ## Uniform conditional comparison without a population gap -/

section
open MeasureTheory Real Finset Set
open scoped BigOperators Matrix ENNReal
noncomputable section
namespace SelfNormalized.WildEndpoint
open Experiments Specification EmpiricalEndpoint EmpiricalReservoir EmpiricalCube
open EmpiricalTwoBands OrdinaryCLT CubeDensityChart EmpiricalMoments EmpiricalGaussian WildCube
variable {ν : ProbabilityMeasure ℝ} {B M κ K T : ℝ}

/-- Pointwise discrepancy between the actual wild CDF and the Gaussian
cube at the sample correlation matrix. -/
def discrepancy {n p:ℕ} [NeZero p] (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ) :=
  |wild ν x {y | maximum .absolute y ≤ t} - diagonalCdf (sampleFactor x) true t|

/-- A common integrable majorant, valid simultaneously at all thresholds in
a bounded interval, including arbitrary data-dependent thresholds. The data
need no Cramér assumption. The constant depends on the dimension. -/
theorem conditional_envelope (p:ℕ) [NeZero p] (weights:matching ν B)
    (mp:0≤M) (kp:0<κ) (K:ℝ) (tp:0≤T) :
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P → momentBound P 4 M →
      spectralBounds P κ K → ∃R:Rows n p→ℝ, Measurable R ∧ Integrable R (sample P n) ∧
      (∫ x,R x ∂sample P n) ≤ C/n ∧ ∀x,∀t∈Icc 0 T,discrepancy ν x t ≤ R x := by
  classical
  obtain ⟨E,Ep,fit⟩ := fit_four_regular (p:=p) (Λ:=K) mp kp
  obtain ⟨H,Hp,cdf⟩ := WildCube.Product.conditional_cube p weights (half_pos kp) (K+κ/2) tp
  refine ⟨E+H*625*(1+p*M),by positivity,?_⟩
  intro n inst P std mom spec
  haveI : IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI : IsProbabilityMeasure (sample P n):= Measure.pi.instIsProbabilityMeasure _
  obtain ⟨Z,zb,good⟩ := fit n P std mom spec
  let S := toMeasurable (sample P n) Z
  let R := fun x:Rows n p => S.indicator (fun _=> (1:ℝ)) x + H*cubePrice x
  have ms : MeasurableSet S := measurableSet_toMeasurable _ _
  have sb : (sample P n).real S ≤ E/n := by
    unfold Measure.real S
    rw [measure_toMeasurable]
    exact zb
  have hi := (integrable_const (μ:=sample P n) (1:ℝ)).indicator ms
  obtain ⟨pi,pb⟩ := mean_price (n:=n) P mom
  refine ⟨R,?_,hi.add (pi.const_mul H),?_,?_⟩
  · exact (measurable_const.indicator ms).add (show Measurable (fun x:Rows n p=>H*cubePrice x) by
      unfold cubePrice;fun_prop)
  · unfold R
    rw [integral_add hi (pi.const_mul H),integral_indicator ms,setIntegral_const,
      smul_eq_mul,mul_one,integral_const_mul]
    apply (add_le_add sb (mul_le_mul_of_nonneg_left pb Hp.le)).trans_eq
    ring
  · intro x t ht
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have pp:0<cubePrice x:=by unfold cubePrice;positivity
    by_cases hx:x∈S
    · unfold R
      rw [indicator_of_mem hx]
      have one : discrepancy ν x t ≤ 1 := by
        change |WildCube.Product.conditional ν (centered x) t - diagonalCdf (sampleFactor x) true t| ≤ 1
        have l : WildCube.Product.conditional ν (centered x) t ∈ Icc (0:ℝ) 1 :=
          ⟨measureReal_nonneg,measureReal_le_one⟩
        have r : diagonalCdf (sampleFactor x) true t ∈ Icc (0:ℝ) 1 :=
          ⟨measureReal_nonneg,measureReal_le_one⟩
        exact abs_le.mpr ⟨by linarith [l.1,r.2],by linarith [l.2,r.1]⟩
      exact one.trans (le_add_of_nonneg_right (mul_pos Hp pp).le)
    · have w := good x (fun z=>hx (subset_toMeasurable (sample P n) Z z))
      have design := WildCube.Product.normDesign x (half_pos kp) w.1
        (fun i=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (w.2.1 i)) w.2.2.1 w.2.2.2.1
      have est := cdf _ _ pp design t ht
      rw [WildCube.Product.normConditional _ ν _ w.2.2.1] at est
      unfold R
      rw [indicator_of_not_mem hx,zero_add]
      exact est

end SelfNormalized.WildEndpoint
end
end

/-! ## Quadratic monomials -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint.Independent
open Experiments Specification EmpiricalEndpoint WildCube
variable {p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ K b ρ : ℝ}

abbrev Index (p:ℕ) := Fin p → Fin 3
def mono (e:Index p) (x:Vec p) := ∏i, (x i)^(e i:ℕ)
def full (t:Index p → ℝ) (x:Vec p) := ∑e ∈ liftIndices p 2,t e*mono e x
def single (j:Fin p) (v:Fin 3) : Index p := fun i=>if i=j then v else 0
def pair (j i:Fin p) : Index p := fun k=>if k=j ∨ k=i then 1 else 0
def coeff (t:Index p → ℝ) (j:Fin p) : Vec p := fun i=>if i=j then 0 else t (pair j i)
def linear (z:Vec p) (x:Vec p) := ∑i, z i * x i
def slope (t:Index p → ℝ) (j:Fin p) (x:Vec p) := t (single j 1)+linear (coeff t j) x
def curve (t:Index p → ℝ) (j:Fin p) := t (single j 2)
def supported (j:Fin p) := (liftIndices p 2).filter fun e => e j≠0

theorem split_index (j:Fin p) {e:Index p} (h:e∈supported j) :
    e=single j 1 ∨ e=single j 2 ∨ ∃i:Fin p, i≠j ∧ e=pair j i := by
  obtain ⟨u,hj⟩ := mem_filter.mp h
  have high := (mem_filter.mp u).2.2
  have low : 1 ≤ (e j).val := Nat.one_le_iff_ne_zero.mpr (fun w=>hj (Fin.ext w))
  by_cases other:∃i:Fin p, i≠j ∧ e i ≠ 0
  · obtain ⟨i,ne,hi⟩ := other
    have low' : 1 ≤ (e i).val := Nat.one_le_iff_ne_zero.mpr (fun w=>hi (Fin.ext w))
    rw [←add_sum_erase _ _ (mem_univ j),←add_sum_erase _ _ (mem_erase.mpr ⟨ne,mem_univ i⟩)] at high
    right;right;refine ⟨i,ne,?_⟩
    funext k
    apply Fin.ext
    by_cases kj:k=j
    · simp [pair,kj];omega
    by_cases ki:k=i
    · simp [pair,ki];omega
    have q : (e k).val ≤ ∑l∈((Finset.univ.erase j).erase i), (e l).val :=
      single_le_sum (f:=fun l=>(e l).val) (fun _ _=>Nat.zero_le _)
        (mem_erase.mpr ⟨ki,mem_erase.mpr ⟨kj,mem_univ _⟩⟩)
    simp [pair,kj,ki];omega
  · have eq : e=single j (e j) := by
      funext i
      by_cases v:i=j
      · simp [v,single]
      · have h0:e i=0 := by_contra fun a=>other ⟨i,v,a⟩
        simp [single,v,h0]
    have w:e j=1 ∨ e j=2 := by omega
    rcases w with w|w
    · left;exact eq.trans (by rw [w])
    · right;left;exact eq.trans (by rw [w])

theorem supp_eq (j:Fin p) : supported j =
    insert (single j 1) (insert (single j 2) ((Finset.univ.erase j).image (pair j))) := by
  classical
  apply Finset.ext;intro e
  simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · intro he
    rcases split_index j he with h|h|⟨i,v,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i,v,h.symm⟩)
  · rintro (rfl|rfl|⟨i,v,rfl⟩)
    · simp [supported,liftIndices,single,apply_ite Fin.val]
    · simp [supported,liftIndices,single,apply_ite Fin.val]
    · have f (k:Fin p) : (pair j i k).val=(if k=j then 1 else 0)+(if k=i then 1 else 0) := by
        by_cases a:k=j
        · simp [a,pair,Ne.symm v]
        · by_cases c:k=i <;>simp [pair,a,c,v]
      simp only [supported,liftIndices,mem_filter,f,sum_add_distrib]
      simp [pair]

end SelfNormalized.WildEndpoint.Independent
end
end

/-! ## The phase as a polynomial in one coordinate -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint.Independent
open Experiments Specification EmpiricalEndpoint WildCube
variable {p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ K b ρ : ℝ}

theorem mono_single (j:Fin p) (r:Fin 3) (x:Vec p) :
    mono (single j r) x=x j^r.val := by
  simp [mono,single,apply_ite Fin.val,ite_pow,apply_ite (fun k:ℕ=>x _^k)]

theorem mono_pair (j i:Fin p) (ne:i≠j) (x:Vec p) :
    mono (pair j i) x=x j*x i := by
  unfold mono
  rw [←mul_prod_erase _ _ (mem_univ j),
    ←mul_prod_erase _ _ (mem_erase.mpr ⟨ne,mem_univ i⟩)]
  have e:(∏k∈((Finset.univ.erase j).erase i),x k^(pair j i k).val)=1 := by
    apply prod_eq_one
    intro k w
    simp [pair,(mem_erase.mp w).1,(mem_erase.mp (mem_erase.mp w).2).1]
  rw [e]
  simp [pair]

theorem slice (t:Index p → ℝ) (j:Fin p) (x:Vec p) :
    ∑ e∈supported j,t e*mono e x=slope t j x*x j+curve t j*(x j)^2 := by
  classical
  have sn (r:Fin 3) : single j r ∉ (Finset.univ.erase j).image (pair j) := by
    intro he
    obtain ⟨i,v,hi⟩ := mem_image.mp he
    have w:=congrFun hi i
    simp [pair,single,(mem_erase.mp v).1] at w
  have ns : single j 1 ≠ single j 2 := fun h => by
    have w:=congrFun h j
    simp [single] at w
  have inj : Set.InjOn (pair j) ↑(Finset.univ.erase j) := by
    intro i hi k _ he
    by_contra ne
    have w:=congrFun he i
    simp [pair,ne,(mem_erase.mp hi).1] at w
  rw [supp_eq,sum_insert (by simpa using And.intro ns (sn 1)),sum_insert (sn 2),
    sum_image inj,mono_single,mono_single]
  have e : (∑i∈Finset.univ.erase j, t (pair j i)*mono (pair j i) x) =
      linear (coeff t j) x*x j := by
    unfold linear
    rw [←add_sum_erase _ _ (mem_univ j),show coeff t j j=0 by simp [coeff],zero_mul,zero_add,
      Finset.sum_mul]
    apply sum_congr rfl;intro i hi
    have ne := (mem_erase.mp hi).1
    rw [mono_pair j i ne,coeff,if_neg ne];ring
  rw [e]
  change t (single j 1)*x j^1+(t (single j 2)*x j^2+_) = _
  unfold slope curve
  ring

theorem update_phase (t:Index p → ℝ) (j:Fin p) (x:Vec p) :
    ∃ c:ℝ,∀y:Vec p,full t (Function.update x j (y j)) =
      c + (slope t j x * y j + curve t j*((y j)^2-1)) := by
  classical
  refine ⟨(∑e∈liftIndices p 2 \ supported j,t e*mono e x)+curve t j,?_⟩
  intro y
  let z := Function.update x j (y j)
  have rest (e:Index p) (he:e∈liftIndices p 2 \ supported j) : mono e z=mono e x := by
    have w:=mem_sdiff.mp he
    have zero:e j=0:=by_contra (fun q=>w.2 (mem_filter.mpr ⟨w.1,q⟩))
    apply prod_congr rfl;intro i _
    by_cases h:i=j
    · simp [h,zero]
    · simp [z,h]
  have sl:slope t j z=slope t j x:=by
    unfold slope linear
    congr 1
    apply sum_congr rfl;intro i _
    by_cases h:i=j
    · simp [h,coeff]
    · simp [z,h]
  unfold full
  rw [←sum_sdiff (show supported j ⊆ liftIndices p 2 from filter_subset ..),slice,
      show Function.update x j (y j)=z from rfl,sl,
      sum_congr (s₁:=liftIndices p 2 \ supported j) rfl (fun e he=>congrArg (t e * ·) (rest e he)),
      show z j=y j by simp [z]]
  ring

end SelfNormalized.WildEndpoint.Independent
end
end

/-! ## Extracting a large coefficient -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint.Independent
open Experiments Specification EmpiricalEndpoint WildCube
variable {p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ K b ρ : ℝ}

def floorK (κ:ℝ) := min 1 κ
def radius (κ b:ℝ) := 1+sqrt (2*b^2/floorK κ)
def cutoffFreq (p:ℕ) (κ b:ℝ) := 1+sqrt ((liftIndices p 2).card*(radius κ b)^2)
def size (t:Index p→ℝ) (j:Fin p) :=
  (t (single j 1))^2+(∑i,(coeff t j i)^2)+(curve t j)^2

theorem dominates (t:Index p→ℝ) (j:Fin p) {e:Index p} (he:e∈supported j) :
    (t e)^2 ≤ size t j := by
  have n : 0≤∑i,(coeff t j i)^2 := by positivity
  unfold size
  rcases split_index j he with a|a|⟨i,ij,rfl⟩
  · rw [a];linarith [sq_nonneg (curve t j)]
  · rw [a];unfold curve;linarith [sq_nonneg (t (single j 1))]
  · have w := single_le_sum (s:=Finset.univ) (f:=fun i=>(coeff t j i)^2)
      (fun i _ => sq_nonneg _) (mem_univ i)
    dsimp only at w
    rw [show coeff t j i=t (pair j i) from if_neg ij] at w
    linarith [sq_nonneg (t (single j 1)),sq_nonneg (curve t j)]

theorem large_slice (t:Index p→ℝ) (kp:0<κ)
    (high:(cutoffFreq p κ b)^2≤∑e∈liftIndices p 2,(t e)^2) :
    ∃ j, 0<size t j ∧ b^2 ≤ floorK κ/2*size t j := by
  have ex : ∃e∈liftIndices p 2, (radius κ b)^2 < (t e)^2 := by
    by_contra! h
    have le := high.trans (sum_le_sum h)
    rw [sum_const,nsmul_eq_mul,cutoffFreq,add_sq,sq_sqrt (by positivity)] at le
    linarith only [le,sqrt_nonneg ((liftIndices p 2).card*(radius κ b)^2)]
  obtain ⟨e,he,gt⟩ := ex
  have je:∃j,e j≠0:=by
    by_contra! h
    have l:=(mem_filter.mp he).2.1
    simp [h] at l
  obtain ⟨j,hj⟩ := je
  have d:=gt.trans_le (dominates t j (mem_filter.mpr ⟨he,hj⟩))
  have v:0<floorK κ:=lt_min zero_lt_one kp
  refine ⟨j,(sq_nonneg _).trans_lt d,?_⟩
  rw [radius,add_sq,sq_sqrt (by positivity)] at d
  have le : 2*b^2/floorK κ ≤ size t j := by linarith [sqrt_nonneg (2*b^2/floorK κ)]
  linarith only [(div_le_iff₀ v).mp le]

def highCost (p:ℕ) := 8*((1+(p:ℝ))^4+1)
def energy (t:Index p→ℝ) (j:Fin p) (x:Vec p) := (slope t j x)^2+(curve t j)^2

theorem energy_bound (t:Index p→ℝ) (j:Fin p) (x:Vec p) :
    (energy t j x)^2 ≤ highCost p * (size t j)^2*(1+‖x‖^4) := by
  let a:=sqrt (size t j)
  have sz:0≤size t j:=by unfold size;positivity
  have ap:0≤a:=sqrt_nonneg _
  have cn:0≤∑i,(coeff t j i)^2:=by positivity
  have cr:(curve t j)^2≤size t j:=by unfold size;linarith [sq_nonneg (t (single j 1))]
  have low:|t (single j 1)|≤a:=by
    apply le_sqrt_of_sq_le;rw [sq_abs];unfold size;linarith [sq_nonneg (curve t j)]
  have ce(i:Fin p):|coeff t j i|≤a:=by
    apply le_sqrt_of_sq_le;rw [sq_abs];unfold size
    linarith [single_le_sum (s:=Finset.univ) (f:=fun i=>(coeff t j i)^2)
      (fun i _=>sq_nonneg _) (mem_univ i),sq_nonneg (t (single j 1)),sq_nonneg (curve t j)]
  have bd:|linear (coeff t j) x|≤p*(a*‖x‖) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have h(i:Fin p):|coeff t j i*x i|≤a*‖x‖:=by
      rw [abs_mul]
      exact mul_le_mul (ce _) (norm_le_pi_norm x i) (abs_nonneg _) ap
    simpa using sum_le_sum (s:=Finset.univ) (fun i _=>h i)
  let r:=max 1 ‖x‖
  have r1:1≤r:=le_max_left ..
  have rp:0≤r:=zero_le_one.trans r1
  have rr:r^4≤1+‖x‖^4:=by
    unfold r;rcases le_total ‖x‖ 1 with u|u
    · rw [max_eq_left u];linarith [pow_nonneg (norm_nonneg x) 4]
    · rw [max_eq_right u];linarith
  have sb:|slope t j x|≤(1+p)*a*r:=by
    apply (abs_add_le ..).trans
    nlinarith only [low,bd,mul_le_mul_of_nonneg_left r1 ap,
      mul_le_mul_of_nonneg_left (le_max_right 1 ‖x‖) (show 0≤(p:ℝ)*a by positivity)]
  have q:=pow_le_pow_left₀ (abs_nonneg _) sb 4
  rw [Even.pow_abs (by decide:Even 4),mul_pow,mul_pow,
    show a^4=(size t j)^2 by rw [show a^4=(a^2)^2 by ring,sq_sqrt sz]] at q
  have z:=q.trans (mul_le_mul_of_nonneg_left rr (by positivity))
  unfold energy highCost
  nlinarith only [z,pow_le_pow_left₀ (sq_nonneg _) cr 2,
    sq_nonneg ((slope t j x)^2-(curve t j)^2),sq_nonneg (size t j),
    mul_nonneg (sq_nonneg (size t j)) (pow_nonneg (norm_nonneg x) 4),
    pow_nonneg (abs_nonneg (slope t j x)) 4,sq_nonneg ((slope t j x)^2)]

end SelfNormalized.WildEndpoint.Independent
end
end

/-! ## A lower bound on its second moment -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint.Independent
open Experiments Specification EmpiricalEndpoint WildCube
variable {p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ K b ρ : ℝ}

variable [NeZero p]
theorem linear_moments (P:RowLaw p) (z:Vec p) (std:standardRows P)
    (mom:momentBound P 4 M) (spec:spectralBounds P κ K) :
    Integrable (linear z) (P:Measure (Vec p)) ∧
    (∫x,linear z x ∂(P:Measure (Vec p))) = 0 ∧
    Integrable (fun x=>linear z x ^ 2) (P:Measure (Vec p)) ∧
    κ*(∑i,z i^2) ≤ ∫x,linear z x ^ 2 ∂(P:Measure (Vec p)) := by
  let μ : Measure (Vec p) := P
  haveI:IsProbabilityMeasure μ:=P.2
  obtain ⟨fi,_⟩:=EmpiricalCalibration.sup_fourth P mom
  have base : Integrable (fun x=>1+‖x‖^4) μ := (integrable_const _).add fi
  have xi (i:Fin p) : Integrable (fun x=>x i) μ := by
    apply base.mono' (measurable_pi_apply i).aestronglyMeasurable
    exact ae_of_all _ fun x => (norm_le_pi_norm x _).trans
      (EmpiricalCalibration.weak_fourth _ (norm_nonneg x)).1
  have xij(i j:Fin p) : Integrable (fun x=>x i*x j) μ := by
    apply base.mono' ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
    filter_upwards with x
    rw [norm_mul]
    apply (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)).trans
    nlinarith [sq_nonneg (1-‖x‖^2)]
  have a(i:Fin p): Integrable (fun x=>z i*x i) μ := (xi i).const_mul _
  have b(i j:Fin p): Integrable (fun x=>z i*(x i*x j)*z j) μ := ((xij i j).const_mul _).mul_const _
  have c(i:Fin p) : Integrable (fun x=>∑j,z i*(x i*x j)*z j) μ :=
    integrable_finset_sum _ (fun j _=>b i j)
  have identity : (fun x=>linear z x^2) = fun x=>∑i,∑j,z i*(x i*x j)*z j := by
    funext x
    unfold linear
    rw [sq,Finset.sum_mul]
    apply sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro j _;ring
  refine ⟨integrable_finset_sum _ (fun i _=>a i),?_,?_,?_⟩
  · unfold linear
    rw [integral_finset_sum _ (fun i _=>a i)]
    apply sum_eq_zero; intro i _
    rw [integral_const_mul,(std i).1,mul_zero]
  · rw [identity];exact integrable_finset_sum _ (fun i _=>c i)
  · rw [identity,integral_finset_sum _ (fun i _=>c i)]
    apply (spec z).1.trans_eq
    apply sum_congr rfl;intro i _
    rw [integral_finset_sum _ (fun j _=>b i j)]
    apply sum_congr rfl;intro j _
    rw [integral_mul_const,integral_const_mul];rfl

theorem energy_lower (P:RowLaw p) (t:Index p→ℝ) (j:Fin p)
    (std:standardRows P) (mom:momentBound P 4 M) (spec:spectralBounds P κ K) :
    Integrable (energy t j) (P:Measure (Vec p)) ∧
    floorK κ*size t j ≤ ∫x,energy t j x ∂(P:Measure (Vec p)) := by
  let μ:Measure (Vec p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  let c:=t (single j 1)
  let z:=coeff t j
  obtain ⟨i,m,si,sm⟩:=linear_moments P z std mom spec
  have id : energy t j = fun x=> (c^2+(curve t j)^2) + 2*c*linear z x + (linear z x)^2 := by
    funext x;unfold energy slope;dsimp [c,z];ring
  have bi : Integrable (fun x=> (c^2+(curve t j)^2)+2*c*linear z x) (P:Measure (Vec p)) := (integrable_const (μ:=μ) (c^2+(curve t j)^2)).add (i.const_mul (2*c))
  rw [id]
  refine ⟨bi.add si,?_⟩
  rw [integral_add bi si,integral_add (integrable_const _) (i.const_mul _),
      integral_const_mul,m,integral_const,measureReal_univ_eq_one,one_smul]
  change floorK κ*(c^2+(∑i,z i^2)+(curve t j)^2) ≤ _
  linarith only [sm,mul_le_mul_of_nonneg_right (show floorK κ ≤ κ from min_le_right ..)
    (show 0≤∑i,z i^2 by positivity),mul_le_mul_of_nonneg_right (show floorK κ≤1 from min_le_left ..)
    (show 0≤c^2+(curve t j)^2 by positivity)]

end SelfNormalized.WildEndpoint.Independent
end
end

/-! ## Probability of an active coefficient -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint.Independent
open Experiments Specification EmpiricalEndpoint WildCube
variable {p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ K b ρ : ℝ}

def tailScale (p:ℕ) (M κ:ℝ) := highCost p*(1+p*M)/floorK κ
def tailMass (p:ℕ) (M κ:ℝ) := floorK κ/(4*tailScale p M κ)
def highSet (t:Index p→ℝ) (j:Fin p) (b:ℝ) := {x | b^2≤energy t j x}
theorem high_m (t:Index p→ℝ) (j:Fin p) (b:ℝ) : MeasurableSet (highSet t j b) := by
  apply measurableSet_le measurable_const
  unfold energy slope linear
  fun_prop
theorem scale_p (p:ℕ) (mp:0≤M) (kp:0<κ) : 0<tailScale p M κ := by
  have f:0<floorK κ:=lt_min zero_lt_one kp
  unfold tailScale highCost;positivity
theorem mass_p (p:ℕ) (mp:0≤M) (kp:0<κ) : 0<tailMass p M κ :=
  div_pos (lt_min zero_lt_one kp) (mul_pos (by norm_num) (scale_p p mp kp))

theorem large_mass [NeZero p] (mp:0≤M) (kp:0<κ) (P:RowLaw p)
    (std:standardRows P) (mom:momentBound P 4 M) (spec:spectralBounds P κ K)
    (t:Index p→ℝ) (high:(cutoffFreq p κ b)^2≤∑e∈liftIndices p 2,(t e)^2) :
    ∃j,tailMass p M κ ≤ (P:Measure (Vec p)).real (highSet t j b) := by
  let μ:Measure (Vec p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  obtain ⟨j,sp,lo⟩:=large_slice t kp high
  let S:=highSet t j b
  let s:=size t j
  let a:=tailScale p M κ
  let k:=floorK κ
  let U:=highCost p
  have up:0<U:=by unfold U highCost;positivity
  have ap:0<a:=scale_p _ mp kp
  have fp:0<k:=lt_min zero_lt_one kp
  have id:a*k=U*(1+p*M):=div_mul_cancel₀ _ fp.ne'
  have hsp:0<s:=sp
  have ms : MeasurableSet S :=high_m t j b
  obtain ⟨fi,m4⟩:=EmpiricalCalibration.sup_fourth P mom
  obtain ⟨ei,lb⟩:=energy_lower P t j std mom spec
  have bd (x:Vec p) : 4*a*s*energy t j x ≤ 4*a*s*b^2+
      U*s^2*(1+‖x‖^4) + 4*a^2*s^2*S.indicator (fun _=> (1:ℝ)) x := by
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      have ub:(energy t j x)^2≤U*s^2*(1+‖x‖^4):=energy_bound t j x
      nlinarith only [ub,sq_nonneg (2*a*s-energy t j x),
        show 0≤4*a*s*b^2 by positivity]
    · rw [indicator_of_not_mem hx]
      have l:energy t j x≤b^2:=le_of_lt (lt_of_not_ge hx)
      nlinarith only [mul_le_mul_of_nonneg_left l (show 0≤4*a*s by positivity),
        show 0≤U*s^2*(1+‖x‖^4) by positivity]
  have i₁ : Integrable (fun x:Vec p=>1+‖x‖^4) μ := (integrable_const _).add fi
  have i₂ : Integrable (fun x:Vec p=>4*a*s*b^2+U*s^2*(1+‖x‖^4)) μ :=
    (integrable_const _).add (i₁.const_mul _)
  have i₃ := ((integrable_const (μ:=μ) (1:ℝ)).indicator ms).const_mul (4*a^2*s^2)
  have q := integral_mono (ei.const_mul (4*a*s)) (i₂.add i₃) bd
  change (∫x,4*a*s*energy t j x ∂μ) ≤ ∫x,4*a*s*b^2+U*s^2*(1+‖x‖^4)+
    4*a^2*s^2*S.indicator (fun _=> (1:ℝ)) x ∂μ at q
  rw [integral_const_mul,integral_add i₂ i₃,integral_add (integrable_const _) (i₁.const_mul _),
    integral_const,integral_const_mul,integral_add (integrable_const (μ:=μ) (1:ℝ)) fi,integral_const_mul,
    integral_indicator ms,setIntegral_const,integral_const] at q
  simp only [smul_eq_mul,mul_one,measureReal_univ_eq_one,one_mul] at q
  change k*s≤∫x,energy t j x ∂μ at lb
  change b^2≤k/2*s at lo
  change (∫x:Vec p,‖x‖^4 ∂μ) ≤ p*M at m4
  refine ⟨j,?_⟩
  change k/(4*a)≤μ.real S
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<a*s^2 by positivity)
  nlinarith only [q,congrArg (fun y:ℝ=>y*s^2) id,
    mul_le_mul_of_nonneg_left lb (show 0≤4*a*s by positivity),
    mul_le_mul_of_nonneg_left lo (show 0≤4*a*s by positivity),
    mul_le_mul_of_nonneg_left m4 (show 0≤U*s^2 by positivity)]

end SelfNormalized.WildEndpoint.Independent
end
end

/-! ## Integrating out one independent coordinate -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint.Independent
open Experiments Specification EmpiricalEndpoint WildCube
variable {p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ K b ρ : ℝ}

def productRow (P:RowLaw p) :=
  ∃ μ:Fin p→ProbabilityMeasure ℝ, (P:Measure (Vec p))=Measure.pi (fun i=>(μ i:Measure ℝ))

def swapOne (j:Fin p) (w:Vec p × Vec p) := Function.update w.1 j (w.2 j)
theorem swap_m (j:Fin p) : Measurable (swapOne j) := by
  apply measurable_pi_lambda;intro i
  by_cases w:i=j
  · subst i;simp only [swapOne,Function.update_self];exact (measurable_pi_apply j).comp measurable_snd
  · simp only [swapOne,Function.update_of_ne w]
    exact (measurable_pi_apply i).comp measurable_fst

theorem swap_preserve (P:RowLaw p) (pr:productRow P) (j:Fin p) :
    MeasurePreserving (swapOne j) ((P:Measure (Vec p)).prod (P:Measure (Vec p))) (P:Measure (Vec p)) := by
  classical
  obtain ⟨μ,h⟩:=pr
  let ν:=fun i=>(μ i:Measure ℝ)
  haveI : ∀i, IsProbabilityMeasure (ν i) := fun i=>(μ i).2
  refine ⟨swap_m j,?_⟩
  rw [h]
  symm
  apply Measure.pi_eq
  intro s ms
  let L:=fun i=>if i=j then Set.univ else s i
  let R:=fun i=>if i=j then s i else Set.univ
  have eq : swapOne j ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ L ×ˢ Set.pi Set.univ R := by
    ext z
    simp only [Set.mem_preimage,swapOne,Set.mem_prod,Set.mem_pi,Set.mem_univ,forall_const]
    constructor
    · intro g
      constructor
      · intro i
        by_cases w:i=j
        · simp [L,w]
        · simpa [w,L] using g i
      · intro i
        by_cases w:i=j
        · subst i;simpa [R] using g j
        · simp [w,R]
    · rintro ⟨l,r⟩ i
      by_cases w:i=j
      · subst i;simpa [R] using r j
      · simpa [w,L] using l i
  rw [Measure.map_apply (swap_m j) (MeasurableSet.pi Set.countable_univ (fun i _=>ms i)),eq,
    Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,←Finset.prod_mul_distrib]
  apply prod_congr rfl;intro i _
  by_cases w:i=j
  · subst i;simp [L,R]
  · simp [L,R,w]

def phase (t:Index p→ℝ) (x:Vec p) := Complex.exp (Complex.I*(full t x:ℂ))
theorem pm (t:Index p→ℝ) : Measurable (phase t) := by unfold phase full mono;fun_prop
theorem pu (t:Index p→ℝ) (x:Vec p) : ‖phase t x‖=1 := by
  unfold phase;rw [mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem conditional_gap (P:RowLaw p) {m:ℕ} (hm:1≤m) (gap:projectedGap P m b ρ)
    (t:Index p→ℝ) (j:Fin p) (x:Vec p) (hx:x∈highSet t j b) :
    ‖∫ y, phase t (swapOne j (x,y)) ∂(P:Measure (Vec p))‖ ≤ ρ := by
  let u:Vec p:=fun _=>slope t j x
  let v:Vec p:=fun _=>curve t j
  have g:=gap {j} (singleton_nonempty _) (by simpa using hm) u v
    (by rw [Finset.sum_singleton];exact hx)
  simp only [Finset.sum_singleton] at g
  obtain ⟨c,h⟩ := update_phase t j x
  have eq (y:Vec p) : phase t (swapOne j (x,y)) =
      Complex.exp ((c:ℂ)*Complex.I) *
        Complex.exp (Complex.I * ((u j*y j+v j*((y j)^2-1):ℝ):ℂ)) := by
    unfold phase swapOne
    rw [←Complex.exp_add,h]
    dsimp only [u,v]
    congr 1;push_cast;ring
  simp_rw [eq]
  rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact g

end SelfNormalized.WildEndpoint.Independent
end
end

/-! ## Coverage under the marginal gap for product laws -/

section
open MeasureTheory Real Filter Finset Set
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint.Independent
open Experiments Specification EmpiricalEndpoint WildCube
variable {p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ K b ρ : ℝ}

def newGap (p:ℕ) (M κ ρ:ℝ) := 1-(1-ρ)*tailMass p M κ

theorem lift_of_product [NeZero p] (mp:0≤M) (kp:0<κ) (ru:ρ<1) (P:RowLaw p)
    (pr:productRow P) (std:standardRows P) (mom:momentBound P 4 M)
    (spec:spectralBounds P κ K) {m:ℕ} (hm:1≤m) (gap:projectedGap P m b ρ) :
    liftGap P 2 (cutoffFreq p κ b) (newGap p M κ ρ) := by
  classical
  intro t high
  obtain ⟨j,jp⟩:=large_mass mp kp P std mom spec t high
  let μ:Measure (Vec p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  let S:=highSet t j b
  have ms:MeasurableSet S:=high_m t j b
  let f:Vec p × Vec p → ℂ := phase t ∘ swapOne j
  have mf:Measurable f:=(pm _).comp (swap_m _)
  have bnd (x):‖f x‖≤1:=(pu ..).le
  have fi:Integrable f (μ.prod μ) :=
    (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ bnd)
  have e : (∫x,phase t x ∂μ)=∫x,∫y,f (x,y) ∂μ ∂μ := by
    have h:=swap_preserve P pr j
    have r:=integral_map (μ:=(P:Measure (Vec p)).prod (P:Measure (Vec p))) h.measurable.aemeasurable (pm t).aestronglyMeasurable
    rw [h.map_eq] at r
    exact r.trans (integral_prod f fi)
  change ‖∫x,phase t x ∂μ‖≤_
  rw [e]
  have bound (x:Vec p) : ‖∫y,f (x,y) ∂μ‖≤1-S.indicator (fun _ => 1-ρ) x := by
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,sub_sub_cancel]
      exact conditional_gap P hm gap t j x hx
    rw [indicator_of_not_mem hx,sub_zero]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ (fun y=>bnd (x,y))) |>.trans (by simp)
  have hi := (integrable_const (μ:=μ) (1-ρ)).indicator ms
  have q := integral_mono fi.integral_prod_left.norm ((integrable_const (1:ℝ)).sub hi) bound
  apply (norm_integral_le_integral_norm _).trans (q.trans _)
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hi,integral_const,measureReal_univ_eq_one,
    one_smul,integral_indicator ms,setIntegral_const,smul_eq_mul]
  unfold newGap
  apply sub_le_sub_left
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right jp (sub_nonneg.mpr ru.le)

/-- For product laws in any fixed dimension only the one-coordinate projection
condition is needed. All coordinates may have different marginal laws. -/
theorem independent_coverage (p:ℕ) [NeZero p] {η β:ℝ}
    (h : Parameters ν B η β M κ K b ρ) :
    ∃ C:ℝ, 0<C ∧ ∀ (n:ℕ) [NeZero n] (P:RowLaw p), productRow P →
      standardRows P → momentBound P 4 M → spectralBounds P κ K →
      projectedGap P 1 b ρ → uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C/n := by
  have cp:0<cutoffFreq p κ b:=by unfold cutoffFreq;positivity
  have r1:newGap p M κ ρ<1:=sub_lt_self 1
    (mul_pos (sub_pos.mpr h.gap_hi) (mass_p _ h.moment h.lower))
  obtain ⟨C,pos,bound⟩:=fixed_lift p h.weights h.eta_pos h.eta_lt.le h.moment h.lower
    (h.lower.trans_le h.ordered) cp r1
  refine ⟨C,pos,?_⟩
  intro n inst P pr std mom spec gap
  exact bound n P std mom spec (lift_of_product h.moment h.lower h.gap_hi P pr std mom spec le_rfl gap)

end SelfNormalized.WildEndpoint.Independent
end
end

/-! ## A qualitative growing-dimension consequence -/

section
open MeasureTheory Real Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.WildEndpoint
open Experiments Specification WildCube Independent
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

def regularClass {p:ℕ} (P:RowLaw p) (b ρ:ℝ) : Prop :=
  liftGap P 2 b ρ ∨ (productRow P ∧ projectedGap P 1 b ρ)

theorem regular_rate (h:Parameters ν B η β M κ K b ρ) (p:ℕ) :
    ∃C:ℝ, 0<C ∧ ∀ [NeZero p] (n:ℕ) [NeZero n] (P:RowLaw p), standardRows P →
      momentBound P 4 M → spectralBounds P κ K → regularClass P b ρ →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C/n := by
  by_cases hp:p=0
  · exact ⟨1,zero_lt_one,by intro v;exact False.elim (NeZero.ne p hp)⟩
  letI : NeZero p := ⟨hp⟩
  obtain ⟨D,dp,gen⟩:=fixed_lift p h.weights h.eta_pos h.eta_lt.le h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_hi
  obtain ⟨A,ap,prod⟩:=independent_coverage p h
  refine ⟨max D A,lt_max_of_lt_left dp,?_⟩
  intro inst n ninst P std mom spec g
  rcases g with g|⟨pr,g⟩
  · exact (gen n P std mom spec g).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  · exact (prod n P pr std mom spec g).trans
      (div_le_div_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))

/-- A diagonal consequence for increasing dimension. The cutoff is existential.
No polynomial or exponential growth rate is asserted for this cutoff. -/
theorem growing_window (h:Parameters ν B η β M κ K b ρ) :
    ∃d:ℕ→ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀(n p:ℕ)[NeZero n][NeZero p],p≤d n→∀P:RowLaw p,
      standardRows P → momentBound P 4 M → spectralBounds P κ K → regularClass P b ρ →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ (1+log n)/n := by
  classical
  choose C pos bound using regular_rate h
  let U:=fun n:ℕ => 1+log (max (n:ℝ) 1)
  have inc:Monotone U:=by
    intro i j le
    exact add_le_add le_rfl (log_le_log (show 0<max (i:ℝ) 1 by positivity)
      (max_le_max (show (i:ℝ)≤j by exact_mod_cast le) le_rfl))
  have grow:Tendsto U atTop atTop:=by
    apply tendsto_atTop.2;intro x
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (exp x)]
      with i hi
    have v := log_le_log (exp_pos x) (hi.trans (le_max_left (i:ℝ) 1))
    rw [log_exp] at v
    unfold U;linarith
  let valid := fun n m:ℕ => ∀i:ℕ,i≤m→C i ≤ U n
  let d:=fun n:ℕ=>Nat.findGreatest (valid n) n
  have mono:Monotone d:=by
    intro i j le
    exact Nat.findGreatest_mono (P:=valid i) (Q:=valid j)
      (fun _ good m ml=>(good m ml).trans (inc le)) le
  refine ⟨d,mono,?_,?_⟩
  · apply tendsto_atTop.2;intro m
    have ev : ∀ᶠ n in atTop,valid n m := by
      have all := Filter.eventually_all.mpr
        (fun i:Fin (m+1)=>grow.eventually_ge_atTop (C i.val))
      filter_upwards [all] with n hv
      exact fun i il=>hv ⟨i,by omega⟩
    filter_upwards [ev,eventually_ge_atTop m] with n good le
    exact Nat.le_findGreatest le good
  · intro n p ns ps pd P std mom spec reg
    have nd:d n≠0:=ne_of_gt ((NeZero.pos p).trans_le pd)
    have good:valid n (d n) := Nat.findGreatest_of_ne_zero rfl nd
    have bnd:=good p pd
    have n1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
    dsimp only [U] at bnd
    rw [max_eq_left n1] at bnd
    exact (bound p n P std mom spec reg).trans (div_le_div_of_nonneg_right bnd (Nat.cast_nonneg _))

end SelfNormalized.WildEndpoint
end
end
