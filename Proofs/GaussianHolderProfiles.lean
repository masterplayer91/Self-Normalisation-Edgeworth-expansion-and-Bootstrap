import GaussianHolderBounds

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

structure BinaryIntervals (p : ℕ) where
  A : Matrix (Fin p) (Fin p) ℝ
  K : ℝ
  u : Vec p
  v : Vec p
  lo : Vec p
  hi : Vec p
  kpos : 0<K
  order : ∀ j,lo j≤hi j
  outPos : ∀ j,0<u j
  inPos : ∀ j,0<u j+v j

namespace BinaryIntervals
variable {p : ℕ} (d : BinaryIntervals p)
def phi (j : Fin p) := logI d.K (d.u j) (d.v j) (d.lo j) (d.hi j)
def first (t : ℝ) (j : Fin p) := bI d.K (d.u j) (d.v j) (d.lo j) (d.hi j) t
def second (t : ℝ) (j : Fin p) := cI d.K (d.u j) (d.v j) (d.lo j) (d.hi j) t
def vel (t : ℝ) (j : Fin p) := vI d.K (d.u j) (d.v j) (d.lo j) (d.hi j) t

def pos (j : Fin p) (t x : ℝ) : 0 < intervalProfile (d.u j) (d.v j) (d.lo j) (d.hi j) t x :=
  (lt_min (d.outPos _) (d.inPos _)).trans_le (profile_interval_bounds (d.order _)).1

private theorem jet (t : ℝ) (ht : 0<t) (j : Fin p) (x : ℝ) :
    let H:=interval_heat (d.u j) (d.v j) (d.lo j) (d.hi j) t ht
    H.dx x=dxInterval (d.v j) (d.lo j) (d.hi j) t x ∧
    H.dxx x=dxxInterval (d.v j) (d.lo j) (d.hi j) t x ∧
    H.dt x=dtInterval (d.v j) (d.lo j) (d.hi j) t x := by
  simp [interval_heat,ScalarHeat.lin,ScalarHeat.constant,halfspace_heat,dxInterval,dxxInterval,dtInterval,dxSide,dxxSide,dtSide,scalTheta]

theorem scalardata (t : ℝ) (ht : 0<t) (j : Fin p) :
    (∀x, HasDerivAt (fun τ=>d.phi j τ x) (d.vel t j x) t) ∧
    (∀x, HasDerivAt (d.phi j t) (d.first t j x) x) ∧
    (∀x, HasDerivAt (d.first t j) (d.second t j x) x) ∧
    (∀x, 2*d.vel t j x=d.second t j x+d.K*(d.first t j x)^2) := by
  have H := log_heat d.kpos (interval_heat (d.u j) (d.v j) (d.lo j) (d.hi j) t ht) (d.pos j t)
  simpa only [phi,first,second,vel,logI,bI,cI,vI,(d.jet t ht j _).1,(d.jet t ht j _).2.1,(d.jet t ht j _).2.2] using H

theorem scalarcurve (t : ℝ) (ht : 0<t) (j : Fin p) (x : ℝ→ℝ) (β : ℝ) (hx : HasDerivAt x β t) :
    HasDerivAt (fun τ=>d.phi j τ (x τ)) (d.vel t j (x t)+d.first t j (x t)*β) t := by
  have H := ((interval_along (d.u j) (d.v j) (d.lo j) (d.hi j) t ht x β hx).log (d.pos j t (x t)).ne').div_const d.K
  convert H using 1
  simp only [vel,first,vI,bI,(d.jet t ht j _).1,(d.jet t ht j _).2.2];ring

def scale (t : ℝ) := sqrt (1-t)
def z (t : ℝ) (g : Vec p) := latent d.A (scale t) g
def value (t : ℝ) (g : Vec p) := product d.phi t (d.z t g)
def grad (j : Fin p) (t : ℝ) (g : Vec p) := gradForm d.phi (d.first t) d.A t (d.z t g) j
def curv (j : Fin p) (t : ℝ) (g : Vec p) := curvForm d.phi (d.first t) (d.second t) d.A t (d.z t g) j
def time (t : ℝ) (g : Vec p) := d.value t g*(∑j,d.vel t j (d.z t g j))
def change (t : ℝ) (g : Vec p) := d.time t g - (1/(2*scale t))*(∑j,g j*d.grad j t g)

theorem value_eq (t : ℝ) (g : Vec p) :
    d.value t g = ∏j,(intervalProfile (d.u j) (d.v j) (d.lo j) (d.hi j) t (d.z t g j))^(d.K⁻¹) := by
  unfold value product
  rw [Real.exp_sum];apply prod_congr rfl;intro j _
  rw [Real.rpow_def_of_pos (d.pos j t _)]; rfl

theorem velocity (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (g : Vec p) : HasDerivAt (fun τ => d.value τ g) (d.change t g) t := by
  have sc : HasDerivAt scale (-(1/(2*scale t))) t := by
    convert (((hasDerivAt_id t).const_sub 1).sqrt (by dsimp;linarith [ht.2])) using 1
    dsimp [scale];ring
  have H := latent_time_der d.phi (d.first t) (d.vel t) d.A scale _ t g sc (d.scalarcurve t ht.1)
  convert H using 1
  dsimp [change,time,value,grad,z];ring

theorem meas_fields (t : ℝ) : Measurable (d.value t) ∧ Measurable (d.time t) ∧
    (∀j,Measurable (d.grad j t)) ∧ (∀j,Measurable (d.curv j t)) ∧ Measurable (d.change t) := by
  have mc : Measurable gaussianCdf := (continuous_iff_continuousAt.mpr (fun x => (cdf_derivative x).continuousAt)).measurable
  have md : Measurable density := (continuous_iff_continuousAt.mpr (fun x => (density_derivative x).continuousAt)).measurable
  have sources (j : Fin p) : Measurable (fun g => d.z t g j) := by unfold z latent correlatedObservation;fun_prop
  have scalar (j : Fin p) : Measurable (d.phi j t) ∧ Measurable (d.vel t j) ∧ Measurable (d.first t j) ∧ Measurable (d.second t j) := by
    refine ⟨?_,?_,?_,?_⟩
    · unfold phi logI intervalProfile halfSpace;fun_prop
    · unfold vel vI dtInterval dtSide scalTheta intervalProfile halfSpace;fun_prop
    · unfold first bI dxInterval dxSide scalTheta intervalProfile halfSpace;fun_prop
    · unfold second cI dxInterval dxxInterval dxSide dxxSide scalTheta intervalProfile halfSpace;fun_prop
  have f (j) := (scalar j).1.comp (sources j)
  have v (j) := (scalar j).2.1.comp (sources j)
  have b (j) := (scalar j).2.2.1.comp (sources j)
  have c (j) := (scalar j).2.2.2.comp (sources j)
  have val : Measurable (d.value t) := by unfold value product;fun_prop
  have tm : Measurable (d.time t) := by unfold time;fun_prop
  have gr (j) : Measurable (d.grad j t) := by unfold grad gradForm;change Measurable (fun g => d.value t g*_);fun_prop
  have cv (j) : Measurable (d.curv j t) := by unfold curv curvForm;change Measurable (fun g => d.value t g*_);fun_prop
  exact ⟨val,tm,gr,cv,by unfold change;fun_prop⟩
end BinaryIntervals
end SelfNormalized.GaussianHolderHeat
