import Theorem43SingleConcentration
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Theorem 4.3. The single wild bootstrap for absolute maxima

This file proves the signed Gaussian sharpness assertion in the manuscript
for every exponent in (0, 1/2), and a finite-sample Gaussian upper bound.
The statistic uses the same sample to compute the observed maximum and
the conditional critical value. The rows in the resample are centered and
each denominator is recomputed. No approximation to the algorithm enters
the statement. The principal results in SelfNormalized.WildCube.Cone are

* theorem_4_3_single_gaussian and signed_limit, the signed Gaussian limit
* fourth_lower and undercoverage, the sign of the limiting constant
* uniform_expansion, a uniform signed expansion on compact level intervals
* sharp_window, matching finite-sample bounds for sufficiently large p
* uniform_rate, the quadratic log rate for independent Gaussian entries
  for all p ≥ n^K with a fixed K and no upper cutoff on p
* admissible_sharp, rate_floor and no_smaller_rate, the lower bound within
  the assumed class, including the projected gap and dimension restriction
* single_cube_root, the general theorem at the verified cube-root rate
* single_iff_upper, the precise outstanding assertion.

The general iid upper bound in WildCube.Theorem43Single is separate.
This module supplies its Gaussian sharpness conjunct in full. It only treats
the single wild bootstrap.
-/

/-! ## Form -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

abbrev Frame (n : ℕ) := Fin n → vectorN n
abbrev BasisN (n : ℕ) := OrthonormalBasis (Fin n) ℝ (vectorN n)

def energy (v : Frame n) (z : vectorN n) := ∑ i, ⟪v i,z⟫^2
def form (u : vectorN n) (v : Frame n) (r : ℝ) (z : vectorN n) :=
  ⟪u,z⟫^2 - r*energy v z

def rankOne (v : vectorN n) : Module.End ℝ (vectorN n) :=
  (innerSL ℝ v).toLinearMap.smulRight v

def scatter (v : Frame n) : Module.End ℝ (vectorN n) := ∑ i, rankOne (v i)

theorem energy_nn (v : Frame n) (z : vectorN n) : 0 ≤ energy v z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pair (v : Frame n) (y z : vectorN n) :
    ⟪y,scatter v z⟫ = ∑ i, ⟪v i,y⟫*⟪v i,z⟫ := by
  rw [scatter,LinearMap.sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪y,⟪v i,z⟫ • v i⟫ = _
  rw [real_inner_smul_right,real_inner_comm y,mul_comm]

theorem self_pair (v : Frame n) (z : vectorN n) :
    ⟪z,scatter v z⟫ = energy v z := by
  rw [pair,energy]; simp_rw [sq]

def operator (u : vectorN n) (v : Frame n) (r : ℝ) :=
  rankOne u - r • scatter v

theorem bilinear (u : vectorN n) (v : Frame n) (r : ℝ) (y z : vectorN n) :
    ⟪y,operator u v r z⟫ = ⟪u,y⟫*⟪u,z⟫ - r*⟪y,scatter v z⟫ := by
  change ⟪y,⟪u,z⟫ • u - r • scatter v z⟫ = _
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm y,mul_comm]

theorem symmetric (u : vectorN n) (v : Frame n) (r : ℝ) :
    (operator u v r).IsSymmetric := by
  intro y z
  rw [real_inner_comm z,bilinear,bilinear,pair,pair]
  simp_rw [mul_comm ⟪u,z⟫,mul_comm ⟪_,z⟫]

theorem self_form (u : vectorN n) (v : Frame n) (r : ℝ) (z : vectorN n) :
    ⟪z,operator u v r z⟫ = form u v r z := by rw [bilinear,self_pair,form,sq]

theorem parseval (b : BasisN n) (z : vectorN n) : ∑ i, ⟪b i,z⟫^2 = ‖z‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl (fun i _ => by rw [sq,real_inner_comm z])

structure Spectrum (u : vectorN n) (v : Frame n) (r : ℝ)
    (b : BasisN n) (d : Fin n → ℝ) : Prop where
  eig : ∀ i, operator u v r (b i) = d i • b i

theorem diagonalize (u : vectorN n) (v : Frame n) (r : ℝ) :
    ∃ (b : BasisN n) (d : Fin n → ℝ), Spectrum u v r b d := by
  have h := symmetric u v r
  exact ⟨h.eigenvectorBasis finrank_euclideanSpace_fin,h.eigenvalues finrank_euclideanSpace_fin,
    ⟨fun i => h.apply_eigenvectorBasis finrank_euclideanSpace_fin i⟩⟩

end SelfNormalized.WildCube.Cone
end
end

/-! ## Trace -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {u : vectorN n} {v : Frame n} {r : ℝ}
  {b : BasisN n} {d : Fin n → ℝ} {j : Fin n}

def trace (v : Frame n) := ∑ i, ‖v i‖^2
def squareTrace (v : Frame n) := ∑ i, energy v (v i)

theorem Spectrum.left (h : Spectrum u v r b d) (z : vectorN n) (i) :
    ⟪b i,operator u v r z⟫ = d i*⟪b i,z⟫ := by
  rw [←symmetric u v r (b i) z,h.eig,real_inner_smul_left]

theorem Spectrum.expand (h : Spectrum u v r b d) (z : vectorN n) :
    form u v r z = ∑ i, d i*⟪b i,z⟫^2 := by
  rw [←self_form,←b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.left,real_inner_comm z]
  ring

theorem Spectrum.at_basis (h : Spectrum u v r b d) (i : Fin n) :
    d i = ⟪b i,u⟫^2 - r*energy v (b i) := by
  have a := self_form u v r (b i)
  rw [h.eig,real_inner_smul_right,real_inner_self_eq_norm_sq,b.norm_eq_one,
    one_pow,mul_one,form,real_inner_comm (b i)] at a
  exact a

theorem Spectrum.rotate (h : Spectrum u v r b d) (z : Fin n → ℝ) :
    form u v r (vec (rot b.repr.symm z)) = ∑ i, d i*z i^2 := by
  rw [h.expand,vec_rot]
  apply Finset.sum_congr rfl
  intro i _
  rw [←OrthonormalBasis.repr_apply_apply,b.repr.apply_symm_apply];rfl

theorem sum_energy (v : Frame n) (b : BasisN n) :
    ∑ i, energy v (b i) = trace v := by
  unfold energy trace
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.sum_congr rfl (fun j _ => congrArg (· ^ 2) (real_inner_comm (b j) (v i)))).trans
    (parseval b (v i))

theorem Spectrum.sum (h : Spectrum u v r b d) :
    ∑ i, d i = ‖u‖^2 - r * trace v := by
  simp_rw [h.at_basis]
  rw [Finset.sum_sub_distrib,parseval,← Finset.mul_sum,sum_energy]

theorem Spectrum.weighted (h : Spectrum u v r b d) :
    ∑ i, d i * energy v (b i) = energy v u - r * squareTrace v := by
  simp only [energy,Finset.mul_sum]
  rw [Finset.sum_comm,squareTrace,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ⟪v i,u⟫^2 - r * energy v (v i) = form u v r (v i) by
      rw [form,real_inner_comm u],h.expand]
  exact Finset.sum_congr rfl (fun j _ => by rw [real_inner_comm (v i)])

theorem Spectrum.squares (h : Spectrum u v r b d) :
    ∑ i, (d i)^2 = (‖u‖^2)^2 - 2*r*energy v u + r^2*squareTrace v := by
  have e (i : Fin n) : (d i)^2 =
      d i*⟪b i,u⟫^2 - r*(d i * energy v (b i)) := by
    rw [sq]
    linear_combination d i * h.at_basis i
  simp_rw [e]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,← h.expand,h.weighted,form,
    real_inner_self_eq_norm_sq]
  ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Sign -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {u : vectorN n} {v : Frame n} {r : ℝ}
  {b : BasisN n} {d : Fin n → ℝ} {j : Fin n}

def Bounded (v : Frame n) (B : ℝ) := ∀ z, energy v z ≤ B*‖z‖^2

theorem Spectrum.range (h : Spectrum u v r b d) (r0 : 0 ≤ r) (hv : Bounded v B) (i) :
    -(r*B) ≤ d i ∧ d i ≤ ‖u‖^2 := by
  have e := hv (b i)
  rw [b.norm_eq_one,one_pow,mul_one] at e
  rw [h.at_basis]
  constructor
  · linarith only [sq_nonneg ⟪b i,u⟫,mul_le_mul_of_nonneg_left e r0]
  · have m := abs_real_inner_le_norm (b i) u
    rw [b.norm_eq_one,one_mul] at m
    exact (sub_le_self _ (mul_nonneg r0 (energy_nn ..))).trans
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) m 2)

theorem Spectrum.only (h : Spectrum u v r b d) (r0 : 0 ≤ r) (pos : 0 < d j)
    (i : Fin n) (ne : i ≠ j) : d i ≤ 0 := by
  have oj : ⟪b i,b j⟫ = 0 := b.orthonormal.2 ne
  have oi : ⟪b j,b i⟫ = 0 := b.orthonormal.2 ne.symm
  let z := ⟪u,b j⟫ • b i - ⟪u,b i⟫ • b j
  have zero : ⟪u,z⟫ = 0 := by
    rw [show z = _ from rfl,inner_sub_right,real_inner_smul_right,real_inner_smul_right,mul_comm,sub_self]
  have nonpos : ⟪z,operator u v r z⟫ ≤ 0 := by
    rw [self_form,form,zero]
    linarith only [mul_nonneg r0 (energy_nn v z)]
  have id : ⟪z,operator u v r z⟫ = ⟪u,b j⟫^2*d i + ⟪u,b i⟫^2*d j := by
    unfold z
    simp only [map_sub,map_smul,h.eig,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,oj,oi,real_inner_self_eq_norm_sq,b.norm_eq_one]
    ring
  have g := h.at_basis j
  rw [real_inner_comm u] at g
  have a : 0 < ⟪u,b j⟫^2 := by
    linarith only [g,pos,mul_nonneg r0 (energy_nn v (b j))]
  by_contra! bad
  linarith only [id,nonpos,mul_nonneg (sq_nonneg ⟪u,b i⟫) pos.le,mul_pos a bad]

theorem Spectrum.principal [NeZero n] (h : Spectrum u v r b d)
    (r0 : 0 ≤ r) (hv : Bounded v B) (big : r*B < ‖u‖^2) :
    ∃ j, 0 < d j ∧ ‖u‖^2 - r*B ≤ d j ∧
      (‖u‖^2)^2 - r*energy v u ≤ d j*‖u‖^2 := by
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have b0 : 0 ≤ B := by
    have e := (energy_nn v (b j)).trans (hv _)
    rwa [b.norm_eq_one,one_pow,mul_one] at e
  have up := (mul_nonneg r0 b0).trans_lt big
  have cmp : (‖u‖^2)^2 - r*energy v u ≤ d j*‖u‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    change form u v r u ≤ _
    rw [h.expand,real_inner_self_eq_norm_sq,←parseval b,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (maximal i hi) (sq_nonneg _))
  have l : ‖u‖^2 - r*B ≤ d j := by
    apply le_of_mul_le_mul_right _ up
    linarith only [cmp,mul_le_mul_of_nonneg_left (hv u) r0]
  exact ⟨j,(sub_pos.mpr big).trans_le l,l,cmp⟩

end SelfNormalized.WildCube.Cone
end
end

/-! ## Root -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {u : vectorN n} {v : Frame n} {r : ℝ}
  {b : BasisN n} {d : Fin n → ℝ} {j : Fin n}

theorem scatter_norm (hv : Bounded v B) (u : vectorN n) :
    ‖scatter v u‖^2 ≤ B^2 * ‖u‖^2 := by
  let z := scatter v u
  have low : 0 ≤ ‖z‖^2 := sq_nonneg _
  rcases low.eq_or_lt with zero|pos
  · exact zero.ge.trans (by positivity)
  have eq : ⟪z,scatter v u⟫^2 ≤ energy v z * energy v u := by
    rw [pair]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ⟪v i,z⟫) (fun i => ⟪v i,u⟫)
  change ⟪z,z⟫^2 ≤ _ at eq
  rw [real_inner_self_eq_norm_sq] at eq
  apply le_of_mul_le_mul_left _ pos
  have hi := eq.trans (mul_le_mul (hv z) (hv u) (energy_nn ..) ((energy_nn ..).trans (hv z)))
  change ‖z‖^2*‖z‖^2 ≤ _
  exact (sq _).symm.le.trans (hi.trans_eq (by ring))

theorem Spectrum.residual_sq (h : Spectrum u v r b d) :
    (∑ i, (‖u‖^2 - d i)^2 * ⟪b i,u⟫^2) = r^2 * ‖scatter v u‖^2 := by
  rw [←parseval b (scatter v u),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e := h.left u i
  rw [bilinear,real_inner_self_eq_norm_sq,real_inner_comm (b i) u] at e
  rw [←mul_pow,←mul_pow]
  congr 1
  linarith only [e]

/-- The error in the principal eigenvalue times the numerator variance
is bounded by the square of the size of the perturbation. -/
theorem Spectrum.root [NeZero n] (h : Spectrum u v r b d) (r0 : 0 ≤ r)
    (hv : Bounded v B) (bp : 0 ≤ B) (big : r*B < ‖u‖^2) :
    ∃ j, 0 < d j ∧ ‖u‖^2 - r*B ≤ d j ∧ d j ≤ ‖u‖^2 ∧
      d j*‖u‖^2 - ((‖u‖^2)^2-r*energy v u) ∈ Icc (0:ℝ) ((r*B)^2) := by
  obtain ⟨j,pos,lo,cmp⟩ := h.principal r0 hv big
  have upper := (h.range r0 hv j).2
  refine ⟨j,pos,lo,upper,sub_nonneg.mpr cmp,?_⟩
  have up := (mul_nonneg r0 bp).trans_lt big
  apply le_of_mul_le_mul_left _ up
  have price (i : Fin n) : ‖u‖^2*(d j-d i) ≤ (‖u‖^2-d i)^2 := by
    by_cases e : i = j
    · rw [e,sub_self,mul_zero];exact sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left upper up.le,
      mul_nonpos_of_nonneg_of_nonpos up.le (h.only r0 pos i e),sq_nonneg (d i)]
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (price i) (sq_nonneg ⟪b i,u⟫)
  rw [h.residual_sq] at sum
  simp_rw [mul_assoc (‖u‖^2) (d j - _),sub_mul (d j)] at sum
  rw [←Finset.mul_sum, Finset.sum_sub_distrib,←Finset.mul_sum,parseval,
    ←h.expand,form,real_inner_self_eq_norm_sq] at sum
  exact sum.trans ((mul_le_mul_of_nonneg_left (scatter_norm hv u) (sq_nonneg _)).trans_eq (by ring))

end SelfNormalized.WildCube.Cone
end
end

/-! ## Proj -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- The uncentered and centered experiments correspond to h=0 and h=1/n. -/
def Switch (n : ℕ) (h : ℝ) := 0 ≤ h ∧ (n:ℝ)*h^2 = h
def axisProj (h : ℝ) (z : vectorN n) := z - (h*⟪axis n,z⟫) • axis n
def basis (i : Fin n) : vectorN n := EuclideanSpace.single i 1
def rows (w : Fin n → ℝ) (h : ℝ) : Frame n := fun i => w i • axisProj h (basis i)
def ray (w : Fin n → ℝ) (h : ℝ) := axisProj h (vec w)

theorem raw_switch (n : ℕ) : Switch n 0 := by simp [Switch]
theorem center_switch (n : ℕ) : Switch n (1/(n:ℝ)) := by
  by_cases g : (n:ℝ) = 0
  · simp [Switch,g]
  exact ⟨by positivity,by field_simp;ring⟩

theorem axis_adjoint (h : ℝ) (x y : vectorN n) :
    ⟪axisProj h x,y⟫ = ⟪x,axisProj h y⟫ := by
  rw [axisProj,axisProj,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm (axis n) x]
  ring

variable {h : ℝ}
theorem axis_contract (sw : Switch n h) (x y : vectorN n) :
    ⟪axisProj h x,axisProj h y⟫ = ⟪x,y⟫ - h*⟪axis n,x⟫*⟪axis n,y⟫ := by
  rw [axisProj,axisProj,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
    axis_sq,real_inner_comm (axis n) x]
  linear_combination (⟪axis n,x⟫*⟪axis n,y⟫)*sw.2

theorem axis_norm (sw : Switch n h) (z : vectorN n) :
    ‖axisProj h z‖^2 = ‖z‖^2 - h*⟪axis n,z⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,axis_contract sw,real_inner_self_eq_norm_sq,sq ⟪_,_⟫,mul_assoc]

theorem axis_orth (sw : Switch n h) (x : vectorN n) :
    axisProj h (axisProj h x) = axisProj h x := by
  have e : h * ⟪axis n,axisProj h x⟫ = 0 := by
    rw [axisProj,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,axis_sq]
    linear_combination -⟪axis n,x⟫*sw.2
  conv_lhs => rw [axisProj]
  rw [e,zero_smul,sub_zero]

theorem basis_get (i : Fin n) (z : vectorN n) : ⟪basis i,z⟫ = z i := by
  simp [basis,EuclideanSpace.inner_single_left]
theorem basis_axis (i : Fin n) : ⟪axis n,basis i⟫ = 1 := by
  rw [real_inner_comm,basis_get];rfl

theorem rows_apply (w : Fin n → ℝ) (h : ℝ) (i) (z : vectorN n) :
    ⟪rows w h i,z⟫ = w i*axisProj h z i := by
  rw [rows,real_inner_smul_left,axis_adjoint,basis_get]
theorem row_mass (w : Fin n → ℝ) (h : ℝ) (z : vectorN n) :
    energy (rows w h) z = mass w (axisProj h z) := by simp only [energy,rows_apply,mass]

theorem bounded_rows (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ B)
    (sw : Switch n h) : Bounded (rows w h) (B^2) := by
  intro z
  rw [row_mass]
  have less : ‖axisProj h z‖^2 ≤ ‖z‖^2 :=
    (axis_norm sw z).trans_le (sub_le_self _ (mul_nonneg sw.1 (sq_nonneg _)))
  apply le_trans _ (mul_le_mul_of_nonneg_left less (sq_nonneg _))
  rw [mass,norm_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow,←sq_abs (w i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (sq_nonneg _)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Stats -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {h : ℝ}

def moment (w : Fin n → ℝ) (k : ℕ) := ∑ i, w i ^ k
def offset (w : Fin n → ℝ) (h : ℝ) := h * moment w 1

theorem along_axis (w : Fin n → ℝ) : ⟪axis n,vec w⟫ = moment w 1 := by
  rw [dot,moment]
  apply Finset.sum_congr rfl
  intro i _
  change 1*w i = _
  simp

theorem numerator_sq (w : Fin n → ℝ) (sw : Switch n h) :
    ‖ray w h‖^2 = moment w 2 - h*(moment w 1)^2 := by
  rw [ray,axis_norm sw,norm_sq,along_axis]
  rfl

theorem in_direction (w : Fin n → ℝ) (sw : Switch n h) :
    energy (rows w h) (ray w h) =
      moment w 4 - 2*offset w h*moment w 3 + offset w h^2*moment w 2 := by
  have y (i) : axisProj h (vec w) i = w i - offset w h := by
    rw [axisProj,along_axis]
    change w i - h*moment w 1 * 1 = _
    rw [mul_one,offset]
  rw [ray,row_mass,axis_orth sw,mass,moment,moment,moment,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [y];ring

theorem rows_gram (w : Fin n → ℝ) (sw : Switch n h) (i j) :
    ⟪rows w h i,rows w h j⟫ = w i*w j*((if i=j then 1 else 0)-h) := by
  simp only [rows,real_inner_smul_left,real_inner_smul_right,axis_contract sw,
    basis_axis,basis_get]
  simp [basis,EuclideanSpace.single_apply,mul_assoc];ring

theorem row_trace (w : Fin n → ℝ) (sw : Switch n h) :
    trace (rows w h) = (1-h)*moment w 2 := by
  rw [trace,moment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←real_inner_self_eq_norm_sq,rows_gram w sw,if_pos rfl];ring

theorem row_square_trace (w : Fin n → ℝ) (sw : Switch n h) :
    squareTrace (rows w h) = (1-2*h)*moment w 4 + h^2*(moment w 2)^2 := by
  have per (j i : Fin n) : ⟪rows w h i,rows w h j⟫^2 =
      (if i=j then (1-2*h)*w j^4 else 0) + h^2*w j^2*w i^2 := by
    rw [rows_gram w sw]
    split
    · subst i;ring
    ring
  have per' (j) : energy (rows w h) (rows w h j) =
      (1-2*h)*w j^4 + (h^2*moment w 2)*w j^2 := by
    simp only [energy,per,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      ←Finset.mul_sum]
    rw [moment]; ring
  simp only [squareTrace,per',Finset.sum_add_distrib,←Finset.mul_sum]
  unfold moment;ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Actual -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def prob (w : Fin n → ℝ) (h t : ℝ) :=
  (iidNormal n).real {z | 0 < form (ray w h) (rows w h) (t^2) (vec z)}

theorem form_m (u : vectorN n) (v : Frame n) (r : ℝ) :
    MeasurableSet {z | 0 < form u v r (vec z)} := by
  have c : Continuous (form u v r) := by unfold form energy;fun_prop
  exact measurableSet_lt measurable_const (c.measurable.comp (coeffs n).symm.measurable)

theorem ratio_equiv (a : Fin n → ℝ) (tp : 0 ≤ t) :
    t < |(∑ i, a i)/√(∑ i, (a i)^2)| ↔ 0 < (∑ i, a i)^2 - t^2 * (∑ i, (a i)^2) := by
  have s0 : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases s0.eq_or_lt with z|pos
  · have zero (i) : a i = 0 := by
      have low := Finset.single_le_sum (f:=fun j => (a j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (low.trans z.ge) (sq_nonneg _))
    simp [zero,not_lt.mpr tp]
  rw [←sq_lt_sq₀ tp (abs_nonneg _),sq_abs,div_pow,sq_sqrt s0,lt_div_iff₀ pos,
    sub_pos]

theorem form_event (w : Fin n → ℝ) (h : ℝ) (tp : 0 ≤ t) (z : Fin n → ℝ) :
    0 < form (ray w h) (rows w h) (t^2) (vec z) ↔
    t < ratio (fun i => axisProj h (vec z) i) w := by
  rw [form,ray,axis_adjoint,dot,row_mass,ratio,ratio_equiv _ tp]
  rfl

theorem actual_prob (w : Fin n → ℝ) (tp : 0 ≤ t) :
    1 - q t w = prob w (1/n) t := by
  have eq : {z | score w z ≤ t}ᶜ =
      {z | 0 < form (ray w (1/n)) (rows w (1/n)) (t^2) (vec z)} := by
    ext z
    have e (i : Fin n) :
        axisProj (1/(n:ℝ)) (vec z) i = z i - (∑ j, z j)/(n:ℝ) := by
      rw [axisProj,along_axis]
      change z i-(1/(n:ℝ))*moment z 1*1 = _
      simp [moment,div_eq_mul_inv,mul_comm]
    simp only [mem_compl_iff,mem_setOf_eq,not_le,form_event w _ tp,e]
    rfl
  rw [prob,←eq,measureReal_compl (score_meas w t),measureReal_univ_eq_one]
  rfl

def ones (n : ℕ) : Fin n → ℝ := fun _ => 1

theorem sphere_prob (n : ℕ) (tp : 0 ≤ t) :
    1 - sphereMass n t = prob (ones n) 0 t := by
  have eq : (Student.selfRoot ⁻¹' Icc (-t) t : Set (Fin n → ℝ))ᶜ =
      {z | 0 < form (ray (ones n) 0) (rows (ones n) 0) (t^2) (vec z)} := by
    ext z
    simp only [mem_compl_iff,mem_preimage,mem_Icc,←abs_le,not_le,mem_setOf_eq,
      form_event _ _ tp,axisProj,zero_mul,zero_smul,sub_zero]
    unfold Student.selfRoot Student.total Student.sumsq ratio ones
    simp only [one_mul]
    rfl
  have m : Measurable (Student.selfRoot (n:=n)) := by
    unfold Student.selfRoot Student.total Student.sumsq; fun_prop
  rw [prob,←eq,measureReal_compl (measurableSet_Icc.preimage m),measureReal_univ_eq_one]
  rfl

end SelfNormalized.WildCube.Cone
end
end

/-! ## Split -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {u : vectorN n} {v : Frame n} {r : ℝ}
  {b : BasisN n} {d : Fin n → ℝ} {j : Fin n}

def weightsOf (d : Fin n → ℝ) (j : Fin n) (i : Fin n) :=
  if i = j then 0 else -d i / d j

def quadratic (a z : Fin n → ℝ) := ∑ i, a i*(z i)^2

theorem coeff_eq (dj : 0 < d j) (i) :
    (d j * weightsOf d j i) = (if i = j then d j else 0) - d i := by
  by_cases e : i = j
  · simp [weightsOf,e]
  simp only [weightsOf,if_neg e,zero_sub]
  field_simp;ring

theorem coeff_sq (dj : 0 < d j) (i) :
    (d j)^2 * (weightsOf d j i)^2 = (d i)^2 - (if i = j then (d j)^2 else 0) := by
  rw [←mul_pow,coeff_eq dj]
  by_cases e : i = j <;> simp [e]

theorem Spectrum.coeff_range (h : Spectrum u v r b d) (dj : 0 < d j)
    (r0 : 0 ≤ r) (hv : Bounded v B) (bp : 0 ≤ B) (i) :
    weightsOf d j i ∈ Icc (0:ℝ) (r*B/d j) := by
  by_cases eq : i = j
  · simp [weightsOf,eq,div_nonneg (mul_nonneg r0 bp) dj.le]
  rw [weightsOf,if_neg eq]
  exact ⟨div_nonneg (neg_nonneg.mpr (h.only r0 dj i eq)) dj.le,
    div_le_div_of_nonneg_right (neg_le.mp (h.range r0 hv i).1) dj.le⟩

theorem Spectrum.coeff_sum (h : Spectrum u v r b d) (dj : 0 < d j) :
    d j * moment (weightsOf d j) 1 = d j - (‖u‖^2-r*trace v) := by
  simp only [moment,pow_one,Finset.mul_sum,coeff_eq dj,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,h.sum]

theorem Spectrum.coeff_squares (h : Spectrum u v r b d) (dj : 0 < d j) :
    d j^2 * moment (weightsOf d j) 2 =
      (‖u‖^2)^2 - 2*r*energy v u + r^2*squareTrace v - d j^2 := by
  simp only [moment,Finset.mul_sum,coeff_sq dj,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,h.squares]

theorem diagonal_event (dj : 0 < d j) (z : Fin n → ℝ) :
    (0 < ∑ i, d i*z i^2) ↔ quadratic (weightsOf d j) z < z j^2 := by
  have e (x y : ℝ) : d j*x < d j*y ↔ x < y := ⟨fun k => lt_of_mul_lt_mul_left k dj.le,fun k => mul_lt_mul_of_pos_left k dj⟩
  rw [←e _ (z j^2),quadratic,Finset.mul_sum]
  have eq (i) : d j*(weightsOf d j i*z i^2) =
      (if i=j then d j*z j^2 else 0) - d i*z i^2 := by
    rw [←mul_assoc,coeff_eq dj,sub_mul]
    split
    · subst i;rfl
    simp
  simp only [eq,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact (sub_lt_self_iff ..).symm

theorem diagonal_prob (w : Fin n → ℝ) (k : ℝ)
    (h : Spectrum (ray w k) (rows w k) (t^2) b d) (dj : 0 < d j) :
    prob w k t = (iidNormal n).real {z | quadratic (weightsOf d j) z < z j^2} := by
  have f := (rot_law b.repr.symm).measure_preimage
    (form_m (ray w k) (rows w k) (t^2)).nullMeasurableSet
  rw [prob,Measure.real,←f]
  apply congrArg ENNReal.toReal
  apply congrArg (iidNormal n)
  ext z
  simp only [mem_preimage,mem_setOf_eq,h.rotate,diagonal_event dj]

end SelfNormalized.WildCube.Cone
end
end

/-! ## Slice -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def tail (x : ℝ) := normalRef.real {s | x < s^2}

theorem marginal (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ => x i)
    (iidNormal n) normalRef := by
  let ν := fun _ : Fin n => normalRef
  change MeasurePreserving (Function.eval i) (Measure.pi ν) (ν i)
  refine ⟨measurable_pi_apply i,?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA,←univ_pi_update_univ,Measure.pi_pi]
  have h (j : Fin n) : ν j (Function.update (fun _ : Fin n => univ) i A j) =
      if j=i then ν i A else 1 := by by_cases eq : j=i <;> simp [eq,Function.update]
  simp only [h,Finset.prod_ite_eq',Finset.mem_univ,if_true]

theorem integrate_out (a : Fin n → ℝ) (j : Fin n) (aj : a j = 0) :
    (iidNormal n).real {z | quadratic a z < z j^2} =
    ∫ z, tail (quadratic a z) ∂iidNormal n := by
  let μ := iidNormal n
  let A := {z : Fin n → ℝ | quadratic a z < z j^2}
  let E := {z : (Fin n → ℝ) × (Fin n → ℝ) | quadratic a z.1 < z.2 j ^ 2}
  have m : Measurable (quadratic a) := by unfold quadratic; fun_prop
  have ma : MeasurableSet A := measurableSet_lt m (by fun_prop)
  have me : MeasurableSet E := measurableSet_lt (m.comp measurable_fst) (by fun_prop)
  have eq : exchange j ⁻¹' (A ×ˢ (univ : Set (Fin n → ℝ))) = E := by
    ext z
    have k : quadratic a (mix {j} z) = quadratic a z.1 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases l : i=j <;> simp [l,aj,mix]
    simp only [mem_preimage,mem_prod,A,E,mem_setOf_eq,mem_univ,and_true,exchange,k]
    simp [mix]
  have h := (exchange_law normalRef j).measure_preimage
    (ma.prod (MeasurableSet.univ (α:=Fin n → ℝ))).nullMeasurableSet
  rw [eq] at h
  have g : (μ.prod μ).real E = μ.real A := by
    rw [Measure.real,h]
    change (μ.prod μ).real (A ×ˢ (univ : Set (Fin n → ℝ))) = _
    rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  change μ.real A = _
  rw [←g,(slice μ μ E me).2]
  apply integral_congr_ae
  filter_upwards with z
  have e := (marginal j).measure_preimage
    (show MeasurableSet {s : ℝ | quadratic a z < s^2} from
      measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
  exact congrArg ENNReal.toReal e

end SelfNormalized.WildCube.Cone
end
end

/-! ## Model -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- Finite-sample representation and error on the single positive root.
Here r is the squared threshold, H is an upper bound on squared weights,
V is numerator variance, D the directional energy, T and U are traces. -/
structure Reduction (n : ℕ) (r H V D T U P : ℝ) (l : ℝ) (a : Fin n → ℝ) : Prop where
  pos : 0 < l
  low : V-r*H ≤ l
  high : l ≤ V
  error : l*V - (V^2-r*D) ∈ Icc (0:ℝ) ((r*H)^2)
  bounded : ∀ i, a i ∈ Icc (0:ℝ) (r*H/l)
  first : l*moment a 1 = l - (V-r*T)
  second : l^2*moment a 2 = V^2-2*r*D+r^2*U-l^2
  exact_tail : P = ∫ z, tail (quadratic a z) ∂iidNormal n

theorem reduction [NeZero n] (w : Fin n → ℝ) {k : ℝ} (sw : Switch n k)
    (hw : ∀ i, |w i| ≤ B) (big : t^2*B^2 < ‖ray w k‖^2) :
    ∃ l a, Reduction n (t^2) (B^2) (‖ray w k‖^2)
      (energy (rows w k) (ray w k)) (trace (rows w k)) (squareTrace (rows w k))
      (prob w k t) l a := by
  obtain ⟨b,d,h⟩ := diagonalize (ray w k) (rows w k) (t^2)
  have bd := bounded_rows w hw sw
  obtain ⟨j,pos,low,high,price⟩ := h.root (sq_nonneg _) bd (sq_nonneg _) big
  refine ⟨d j,weightsOf d j,pos,low,high,price,h.coeff_range pos (sq_nonneg _) bd
    (sq_nonneg _),h.coeff_sum pos,h.coeff_squares pos,?_⟩
  rw [diagonal_prob w k h pos]
  exact integrate_out _ j (by simp [weightsOf])

def varianceW (w : Fin n → ℝ) := moment w 2 - (1/(n:ℝ))*(moment w 1)^2
def dirW (w : Fin n → ℝ) := moment w 4 - 2*offset w (1/n)*moment w 3 +
  offset w (1/n)^2*moment w 2
def traceW (w : Fin n → ℝ) := (1-1/(n:ℝ))*moment w 2
def trace2W (w : Fin n → ℝ) := (1-2*(1/(n:ℝ)))*moment w 4 +
  (1/(n:ℝ))^2*(moment w 2)^2

theorem weighted_reduction [NeZero n] (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ B)
    (tp : 0 ≤ t) (big : t^2*B^2 < varianceW w) :
    ∃ l a, Reduction n (t^2) (B^2) (varianceW w) (dirW w) (traceW w) (trace2W w)
      (1-q t w) l a := by
  have h := center_switch n
  have g := reduction w h hw (t:=t) (by rw [numerator_sq w h];exact big)
  rw [actual_prob w tp]
  simp only [numerator_sq w h,in_direction w h,row_trace w h,row_square_trace w h] at g
  exact g

theorem original_reduction (n : ℕ) [NeZero n] (tp : 0 ≤ t) (big : t^2 < (n:ℝ)) :
    ∃ l a, Reduction n (t^2) 1 n n n n (1-sphereMass n t) l a := by
  have e (k : ℕ) : moment (ones n) k = n := by simp [moment,ones]
  have h := raw_switch n
  have g := reduction (ones n) h (B:=1) (by simp [ones]) (t:=t)
    (by simpa [numerator_sq _ h,e] using big)
  rw [sphere_prob n tp]
  simpa only [numerator_sq _ h,in_direction _ h,row_trace _ h,row_square_trace _ h,
    offset,e,one_pow,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero,one_mul] using g

end SelfNormalized.WildCube.Cone
end
end

/-! ## Laplace -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open ScalarEdgeworth
def kernel (x c y : ℝ) := exp (c*(x-y)/2)
def logTilt (x c : ℝ) (a : Fin n → ℝ) :=
  c*x/2 - (∑ i, log (1+c*a i))/2

theorem scalar_laplace {u : ℝ} (hu : 0 ≤ u) :
    (∫ z, exp (-(u*z^2)/2) ∂normalRef) = exp (-(log (1+u))/2) := by
  have g : 0 < 1+u := by positivity
  have eq (z : ℝ) : density z * exp (-(u*z^2)/2) =
      (√(2*π))⁻¹*exp (-((1+u)/2)*z^2) := by
    rw [density_closed,mul_assoc,←exp_add];congr 2;ring
  rw [normalRef,integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  change (∫ z : ℝ, density z * exp (-(u*z^2)/2)) = _
  simp_rw [eq]
  rw [integral_const_mul,integral_gaussian,neg_div,exp_neg,show log (1+u)/2 = log (√(1+u)) by rw [Real.log_sqrt g.le],
    exp_log (by positivity),show π / ((1+u)/2) = (2*π)/(1+u) by field_simp;ring,
    Real.sqrt_div (by positivity)]
  field_simp

theorem gaussian_laplace (x : ℝ) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {c : ℝ} (cp : 0 ≤ c) :
    (∫ z, kernel x c (quadratic a z) ∂iidNormal n) = exp (logTilt x c a) := by
  have eq (z : Fin n → ℝ) : kernel x c (quadratic a z) =
      exp (c*x/2) * ∏ i, exp (-(c*a i*z i^2)/2) := by
    rw [kernel,←Real.exp_sum,←Real.exp_add,←Finset.sum_div,Finset.sum_neg_distrib]
    congr 1
    simp_rw [mul_assoc c (a _) _,←Finset.mul_sum,quadratic]
    ring
  simp_rw [eq]
  rw [integral_const_mul]
  have prod := @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ)
    (fun i z => exp (-(c*a i*z^2)/2)) (fun _ => ⟨normalRef⟩)
    (fun _ => inferInstanceAs (SigmaFinite normalRef))
  apply (congrArg (fun y => exp (c*x/2)*y) prod).trans
  change exp (c*x/2)*(∏ i, ∫ z, exp (-(c*a i*z^2)/2) ∂normalRef) = _
  have each (i) := scalar_laplace (mul_nonneg cp (ha i))
  simp_rw [each]
  rw [←Real.exp_sum,←Real.exp_add,←Finset.sum_div,Finset.sum_neg_distrib,logTilt]
  congr 1; ring

theorem kernel_integrable (x : ℝ) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {c : ℝ} (cp : 0 ≤ c) :
    Integrable (fun z => kernel x c (quadratic a z)) (iidNormal n) := by
  apply (integrable_const (exp (c*x/2))).mono'
    (show Measurable (fun z => kernel x c (quadratic a z)) by unfold kernel quadratic;fun_prop).aestronglyMeasurable
  filter_upwards with z
  have q : 0 ≤ quadratic a z := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  rw [Real.norm_eq_abs,kernel,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  linarith only [mul_nonneg cp q]

end SelfNormalized.WildCube.Cone
end
end

/-! ## Log -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem cubic {x : ℝ} (p : 0 ≤ x) (u : x ≤ 1/2) :
    |log (1+x) - x + x^2/2| ≤ 2*x^3 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg,abs_of_nonneg p];linarith) 2
  rw [abs_neg,abs_of_nonneg p,sub_neg_eq_add] at h
  apply le_trans _ (h.trans (show x^(2+1:ℕ)/(1-x) ≤ 2*x^3 by
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right u (pow_nonneg p 3)]))
  apply le_of_eq
  congr 1
  simp [Finset.sum_range_succ]
  ring

theorem tilt_price {a : Fin n → ℝ} {x c m : ℝ}
    (cp : 0 ≤ c) (range : ∀ i, a i ∈ Icc (0:ℝ) m) (cap : c*m ≤ 1/2) :
    |logTilt x c a - (c*(x-moment a 1)/2+c^2*moment a 2/4)| ≤
      c^3*m*moment a 2 := by
  let f (i) := log (1+c*a i) - c*a i + (c*a i)^2/2
  have individual (i) : |f i| ≤ 2*(c^3*m)*(a i)^2 := by
    have b := mul_le_mul_of_nonneg_left (range i).2 cp
    apply (cubic (mul_nonneg cp (range i).1) (b.trans cap)).trans
    have z := mul_le_mul_of_nonneg_right (range i).2
      (show 0 ≤ 2*c^3*(a i)^2 by positivity)
    linarith only [z]
  have total := (Finset.abs_sum_le_sum_abs f Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => individual i))
  rw [← Finset.mul_sum] at total
  have eq : (∑ i, f i) =
      -2*(logTilt x c a - (c*(x-moment a 1)/2+c^2*moment a 2/4)) := by
    simp only [f,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_pow,←Finset.sum_div,
      ←Finset.mul_sum,logTilt,moment,pow_one]
    ring
  rw [eq,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at total
  unfold moment at *
  linarith only [total]

end SelfNormalized.WildCube.Cone
end
end

/-! ## Hazard -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open ScalarEdgeworth
def bell (x : ℝ) := 2*(1-gaussianCdf (√x))
def hazard (x : ℝ) := density (√x) / √x

theorem tail_eq {x : ℝ} (xp : 0 ≤ x) : tail x = bell x := by
  let A := Ioi (√x)
  let N := fun z : ℝ => -z
  have h : {z : ℝ | x < z^2} = A ∪ N ⁻¹' A := by
    ext z
    have eq : x < z^2 ↔ √x < |z| := by
      rw [←sq_lt_sq₀ (Real.sqrt_nonneg x) (abs_nonneg z),sq_abs,sq_sqrt xp]
    simp only [eq,mem_setOf_eq,mem_union,mem_preimage,A,N,mem_Ioi,lt_abs]
  have d : Disjoint A (N ⁻¹' A) := by
    refine disjoint_left.mpr ?_
    intro z a b
    change √x < z at a
    change √x < -z at b
    linarith [Real.sqrt_nonneg x]
  have neg : normalRef.real (N ⁻¹' A) = normalRef.real A :=
    congrArg ENNReal.toReal ((Symmetry.gaussianReal_symmetric 1).measure_preimage
      measurableSet_Ioi.nullMeasurableSet)
  rw [tail,h,measureReal_union d (measurableSet_Ioi.preimage measurable_neg),neg]
  unfold A
  rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,bell,two_mul]
  rfl

theorem bell_deriv {x : ℝ} (xp : 0 < x) : HasDerivAt bell (-hazard x) x := by
  have h := (((cdf_derivative (√x)).comp x (Real.hasDerivAt_sqrt xp.ne')).const_sub 1).const_mul 2
  convert h using 1
  unfold hazard;ring

theorem hazard_pos {x : ℝ} (xp : 0 < x) : 0 < hazard x := by
  rw [hazard,density_closed];positivity

theorem hazard_rel {x y : ℝ} (xp : 0 < x) (yp : 0 < y) :
    hazard y = hazard x * kernel x 1 y * (√x/√y) := by
  rw [hazard,hazard,density_closed,density_closed,sq_sqrt yp.le,sq_sqrt xp.le,kernel,
    show -y/2 = -x/2+1*(x-y)/2 by ring,exp_add]
  field_simp;ring

theorem kernel_deriv (x c y : ℝ) :
    HasDerivAt (kernel x c) (-(c/2)*kernel x c y) y := by
  have h := (((((hasDerivAt_id' y).const_sub x).const_mul c).div_const 2)).exp
  convert h using 1
  rw [kernel];ring

def rem (x y : ℝ) := bell y - bell x - 2*hazard x*(kernel x 1 y - 1)
def fee (x c y : ℝ) := 8*hazard x / x * (kernel x c y-1)^2

theorem rem_deriv {x y : ℝ} (xp : 0 < x) (yp : 0 < y) :
    HasDerivAt (rem x) (hazard x*kernel x 1 y*(1-√x/√y)) y := by
  have h := ((bell_deriv yp).sub_const (bell x)).sub
    (((kernel_deriv x 1 y).sub_const 1).const_mul (2*hazard x))
  convert h using 1
  rw [hazard_rel xp yp];ring

theorem fee_deriv (x c y : ℝ) :
    HasDerivAt (fee x c) (8*hazard x/x*c*kernel x c y*(1-kernel x c y)) y := by
  convert (((kernel_deriv x c y).sub_const 1).pow 2).const_mul (8*hazard x/x) using 1
  norm_num;ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Major -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem slopes_hi {x y : ℝ} (xp : 0 < x) (le : x ≤ y) :
    0 ≤ hazard x*kernel x 1 y*(1-√x/√y) ∧
    hazard x*kernel x 1 y*(1-√x/√y) ≤
      8*hazard x/x*(1/2)*kernel x (1/2) y*(1-kernel x (1/2) y) := by
  have yp := xp.trans_le le
  have l := Real.sqrt_le_sqrt le
  have s : 0 < √y := by positivity
  have hp := hazard_pos xp
  have kp : 0 < kernel x 1 y := exp_pos _
  have h : 0 ≤ 1-√x/√y := sub_nonneg.mpr (div_le_one_of_le₀ l s.le)
  refine ⟨mul_nonneg (mul_nonneg hp.le kp.le) h,?_⟩
  have f : x/y ≤ √x/√y := by
    rw [←sq_sqrt xp.le,←sq_sqrt yp.le,sqrt_sq (Real.sqrt_nonneg _),sqrt_sq (Real.sqrt_nonneg _),
      ←div_pow]
    exact pow_le_of_le_one (by positivity) (div_le_one_of_le₀ l s.le) (by decide)
  have g : x*(1-√x/√y) ≤ y-x := by
    have m := mul_le_mul_of_nonneg_left (show 1-√x/√y ≤ 1-x/y by linarith) yp.le
    rw [mul_sub y 1 (x/y),mul_one,mul_div_cancel₀ _ yp.ne'] at m
    exact (mul_le_mul_of_nonneg_right le h).trans m
  have a : 1-√x/√y ≤ 4/x * (exp ((y-x)/4)-1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ xp]
    linarith only [g,add_one_le_exp ((y-x)/4)]
  apply (mul_le_mul_of_nonneg_left a (mul_nonneg hp.le kp.le)).trans_eq
  have e : kernel x 1 y*exp ((y-x)/4) = kernel x (1/2) y := by
    rw [kernel,kernel,←exp_add];congr 1;ring
  have e' : kernel x 1 y = kernel x (1/2) y ^ 2 := by
    rw [kernel,kernel,sq,←exp_add];congr 1;ring
  field_simp
  linear_combination 8*x*hazard x*e - 8*x*hazard x*e'

theorem slopes_lo {x y : ℝ} (xp : 0 < x) (le : y ≤ x) (near : x/2 ≤ y) :
    hazard x*kernel x 1 y*(1-√x/√y) ≤ 0 ∧
    8*hazard x/x*1*kernel x 1 y*(1-kernel x 1 y) ≤
      hazard x*kernel x 1 y*(1-√x/√y) := by
  have yp : 0 < y := (half_pos xp).trans_le near
  have l := Real.sqrt_le_sqrt le
  have h : 1 ≤ √x/√y := (one_le_div (by positivity)).mpr l
  have hp := hazard_pos xp
  have kp : 0 < kernel x 1 y := exp_pos _
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le kp.le) (sub_nonpos.mpr h),?_⟩
  have f : √x/√y ≤ x/y := by
    have g : √x/√y ≤ (√x/√y)^2 := by nlinarith
    rwa [div_pow,sq_sqrt xp.le,sq_sqrt yp.le] at g
  have g : x*(√x/√y-1) ≤ 2*(x-y) := by
    rw [le_div_iff₀ yp] at f
    linarith only [mul_le_mul_of_nonneg_right near (sub_nonneg.mpr h), f]
  have a : 8/x * (1-kernel x 1 y) ≤ 1-√x/√y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ xp,kernel]
    linarith only [g,le,add_one_le_exp (1*(x-y)/2)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left a (mul_nonneg hp.le kp.le))

end SelfNormalized.WildCube.Cone
end
end

/-! ## Point -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem segment {x y : ℝ} (xy : x ≤ y) {f g f' g' : ℝ → ℝ}
    (hf : ∀ z ∈ Icc x y, HasDerivAt f (f' z) z)
    (hg : ∀ z ∈ Icc x y, HasDerivAt g (g' z) z)
    (b : ∀ z ∈ Icc x y, 0 ≤ f' z ∧ f' z ≤ g' z) :
    f y - f x ∈ Icc (0:ℝ) (g y - g x) := by
  have inc {w w' : ℝ → ℝ} (hw : ∀ z ∈ Icc x y, HasDerivAt w (w' z) z)
      (hp : ∀ z ∈ Icc x y, 0 ≤ w' z) : w x ≤ w y := by
    have m := monotoneOn_of_hasDerivWithinAt_nonneg (f':=w') (convex_Icc x y)
      (show ContinuousOn w (Icc x y) from fun z hz => (hw z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hw z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => hp z (interior_subset hz))
    exact m (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy) xy
  have cmp : g x - f x ≤ g y - f y :=
    inc (w:=fun z => g z - f z) (w':=fun z => g' z - f' z)
      (fun z hz => (hg z hz).sub (hf z hz)) (fun z hz => sub_nonneg.mpr (b z hz).2)
  exact ⟨sub_nonneg.mpr (inc hf (fun z hz => (b z hz).1)),by linarith⟩

theorem remainder_near {x y : ℝ} (xp : 0 < x) (near : x/2 ≤ y) :
    |rem x y| ≤ fee x 1 y + fee x (1/2) y := by
  have gx := hazard_pos xp
  have ee (c z : ℝ) : 0 ≤ fee x c z := by unfold fee;positivity
  have r : rem x x = 0 := by simp [rem,kernel]
  have w (c) : fee x c x = 0 := by simp [fee,kernel]
  rcases le_total x y with a|a
  · have h := segment a (f:=rem x) (g:=fee x (1/2))
      (f':=fun z => hazard x*kernel x 1 z*(1-√x/√z))
      (g':=fun z => 8*hazard x/x*(1/2)*kernel x (1/2) z*(1-kernel x (1/2) z))
      (fun z hz => rem_deriv xp (xp.trans_le hz.1)) (fun _ _ => fee_deriv ..)
      (fun _ hz => slopes_hi xp hz.1)
    rw [r,w,sub_zero,sub_zero] at h
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_add_of_nonneg_left (ee ..))
  · have h := segment a (f:=fun z => -rem x z) (g:=fun z => -fee x 1 z)
      (f':=fun z => -(hazard x*kernel x 1 z*(1-√x/√z)))
      (g':=fun z => -(8*hazard x/x*1*kernel x 1 z*(1-kernel x 1 z)))
      (fun z hz => (rem_deriv xp ((half_pos xp).trans_le (near.trans hz.1))).neg)
      (fun z _ => (fee_deriv x 1 z).neg)
      (fun z hz => by
        have b := slopes_lo xp hz.2 (near.trans hz.1)
        exact ⟨neg_nonneg.mpr b.1,neg_le_neg b.2⟩)
    simp only [r,w,neg_zero,zero_sub,neg_neg] at h
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_add_of_nonneg_right (ee ..))

def penalty (x y : ℝ) := fee x 1 y + fee x (1/2) y +
  ((1+4*hazard x)*exp (-x))*kernel x 6 y

theorem point_price {x y : ℝ} (xp : 0 < x) (yp : 0 ≤ y) :
    |tail y-tail x-2*hazard x*(kernel x 1 y-1)| ≤ penalty x y := by
  have h := hazard_pos xp
  have c : 0 < kernel x 6 y := exp_pos _
  by_cases near : x/2 ≤ y
  · rw [tail_eq yp,tail_eq xp.le]
    exact (remainder_near xp near).trans (le_add_of_nonneg_right (by positivity))
  have e1 : kernel x 1 y ≤ exp (-x)*kernel x 6 y := by
    rw [kernel,kernel,←exp_add]
    exact exp_le_exp.mpr (by linarith)
  have e2 : 1 ≤ kernel x 1 y := one_le_exp_iff.mpr (by linarith)
  have unit : |tail y-tail x| ≤ 1 := by
    have m (z : ℝ) : tail z ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
    exact abs_le.mpr ⟨by linarith [(m y).1,(m x).2],by linarith [(m y).2,(m x).1]⟩
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2*hazard x) (sub_nonneg.mpr e2))]
  apply le_trans _ (le_add_of_nonneg_left (by unfold fee;positivity :
    0 ≤ fee x 1 y + fee x (1/2) y))
  linarith only [unit,e1,e2,h,mul_le_mul_of_nonneg_left e1 h.le,
    mul_le_mul_of_nonneg_left e2 h.le]

end SelfNormalized.WildCube.Cone
end
end

/-! ## Bound -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def difference (x c : ℝ) (a : Fin n → ℝ) :=
  exp (logTilt x (2*c) a) - 2 * exp (logTilt x c a) + 1

theorem fee_integral {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : ℝ) {c : ℝ} (cp : 0 ≤ c) :
    Integrable (fun z => fee x c (quadratic a z)) (iidNormal n) ∧
    (∫ z, fee x c (quadratic a z) ∂iidNormal n) = 8*hazard x/x*difference x c a := by
  have two : 0 ≤ 2*c := by positivity
  have e (y) : fee x c y = 8*hazard x/x*(kernel x (2*c) y-2*kernel x c y+1) := by
    have sq : kernel x (2*c) y = (kernel x c y)^2 := by
      rw [kernel,kernel,sq,←Real.exp_add];congr 1;ring
    rw [fee,sq]
    ring
  have i := kernel_integrable x ha two
  have j := (kernel_integrable x ha cp).const_mul 2
  have a1 : Integrable (fun z => kernel x (2*c) (quadratic a z) - 2*kernel x c (quadratic a z))
      (iidNormal n) := i.sub j
  simp_rw [e]
  refine ⟨(a1.add (integrable_const _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add a1 (integrable_const _),integral_sub i j,integral_const_mul,
    gaussian_laplace x ha two,gaussian_laplace x ha cp,integral_const,measureReal_univ_eq_one,one_smul]
  rfl

theorem tail_integral {a : Fin n → ℝ} :
    Integrable (fun z => tail (quadratic a z)) (iidNormal n) := by
  let E := {z : (Fin n → ℝ) × ℝ | quadratic a z.1 < z.2^2}
  have m : MeasurableSet E := measurableSet_lt (by unfold quadratic;fun_prop) (by fun_prop)
  exact (slice (iidNormal n) normalRef E m).1

def charge (x : ℝ) (a : Fin n → ℝ) :=
  8*hazard x/x*(difference x 1 a + difference x (1/2) a) +
  ((1+4*hazard x)*exp (-x))*exp (logTilt x 6 a)

theorem tail_bound {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x : ℝ} (xp : 0 < x) :
    |(∫ z, tail (quadratic a z) ∂iidNormal n)-tail x-2*hazard x*(exp (logTilt x 1 a)-1)| ≤
      charge x a := by
  let μ := iidNormal n
  have one := kernel_integrable x ha (show 0 ≤ (1:ℝ) by norm_num)
  have six := kernel_integrable x ha (show 0 ≤ (6:ℝ) by norm_num)
  have f1 := fee_integral ha x (show 0 ≤ (1:ℝ) by norm_num)
  have f2 := fee_integral ha x (show 0 ≤ (1/2:ℝ) by norm_num)
  let f := fun z => tail (quadratic a z)-tail x-2*hazard x*(kernel x 1 (quadratic a z)-1)
  have m : Integrable (fun z => tail (quadratic a z)-tail x) μ :=
    tail_integral.sub (integrable_const _)
  have k : Integrable (fun z => kernel x 1 (quadratic a z)-1) μ := one.sub (integrable_const _)
  have mi : Integrable f μ := m.sub (k.const_mul _)
  have g : Integrable (fun z => fee x 1 (quadratic a z)+fee x (1/2) (quadratic a z)) μ :=
    f1.1.add f2.1
  have h : Integrable (fun z => penalty x (quadratic a z)) μ := g.add (six.const_mul _)
  have p : |∫ z, f z ∂μ| ≤ ∫ z, penalty x (quadratic a z) ∂μ :=
    abs_integral_le_integral_abs.trans (integral_mono mi.abs h
      (fun z => point_price xp (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))))
  unfold f penalty at p
  rw [integral_sub m (k.const_mul _),integral_sub tail_integral (integrable_const _),
    integral_const_mul,integral_sub one (integrable_const _),
    integral_add g (six.const_mul _),integral_add f1.1 f2.1,
    integral_const_mul] at p
  unfold μ at p
  rw [integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul,
    gaussian_laplace x ha (by norm_num : (0:ℝ) ≤ 1),
    gaussian_laplace x ha (by norm_num : (0:ℝ) ≤ 6),f1.2,f2.2,←mul_add] at p
  exact p

end SelfNormalized.WildCube.Cone
end
end

/-! ## Regime -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

def size (P : ι → ℕ) (i : ι) := log (P i)
def scale (N P : ι → ℕ) (i : ι) := sharpScale (N i) (P i)

theorem near_limit {f g r : ι → ℝ} {z : ℝ}
    (main : Tendsto g l (𝓝 z)) (small : Tendsto r l (𝓝 0))
    (close : ∀ᶠ i in l, |f i - g i| ≤ r i) : Tendsto f l (𝓝 z) := by
  have a : Tendsto (fun i => g i - r i) l (𝓝 z) := by simpa using main.sub small
  have b : Tendsto (fun i => g i + r i) l (𝓝 z) := by simpa using main.add small
  apply a.squeeze' b
  · filter_upwards [close] with i h
    linarith only [(abs_le.mp h).1]
  filter_upwards [close] with i h
  linarith only [(abs_le.mp h).2]

theorem scaled_exp {s f : ι → ℝ} {z : ℝ}
    (sp : ∀ᶠ i in l, 0 < s i) (s0 : Tendsto s l (𝓝 0))
    (main : Tendsto (fun i => f i / s i) l (𝓝 z)) :
    Tendsto (fun i => (exp (f i)-1)/s i) l (𝓝 z) := by
  have f0 : Tendsto f l (𝓝 0) := by
    have w := main.mul s0
    rw [mul_zero] at w
    apply w.congr'
    filter_upwards [sp] with i h
    exact div_mul_cancel₀ _ h.ne'
  have sm := main.mul f0
  rw [mul_zero] at sm
  apply near_limit main sm
  filter_upwards [sp, f0.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1))] with i h b
  have bound := abs_exp_sub_one_sub_id_le (show |f i| ≤ 1 from abs_le.mpr ⟨b.1.le,b.2.le⟩)
  rw [←sub_div,abs_div,abs_of_pos h,div_mul_eq_mul_div,←sq]
  exact div_le_div_of_nonneg_right bound h.le

structure Regime (l : Filter ι) (N P : ι → ℕ) (X : ι → ℝ) (J : ℝ) : Prop where
  n_top : Tendsto (fun i => (N i:ℝ)) l atTop
  log_top : Tendsto (size P) l atTop
  s_zero : Tendsto (scale N P) l (𝓝 0)
  radius : Tendsto (fun i => X i/size P i) l (𝓝 2)
  density : Tendsto (fun i => (P i:ℝ)*(2*hazard (X i))) l (𝓝 J)
  rare : Tendsto (fun i => (P i:ℝ)*exp (-(X i))/scale N P i) l (𝓝 0)

theorem Regime.pos (h : Regime l N P X J) :
    ∀ᶠ i in l, 0 < (N i:ℝ) ∧ 0 < size P i ∧ 0 < scale N P i := by
  filter_upwards [h.n_top.eventually (eventually_gt_atTop 0),
    h.log_top.eventually (eventually_gt_atTop 0)] with i a b
  exact ⟨a,b,div_pos (pow_pos b 2) a⟩

theorem Regime.x_top (h : Regime l N P X J) : Tendsto X l atTop := by
  apply (h.radius.pos_mul_atTop (by norm_num) h.log_top).congr'
  filter_upwards [h.pos] with i b
  exact div_mul_cancel₀ _ b.2.1.ne'

theorem Regime.x_small (h : Regime l N P X J) :
    Tendsto (fun i => X i/(N i:ℝ)) l (𝓝 0) := by
  have z := h.radius.mul (h.s_zero.div_atTop h.log_top)
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards [h.pos] with i b
  have j := b.2.1
  have k := b.1
  change X i / size P i * (((size P i)^2 / (N i:ℝ))/size P i) = _
  field_simp;ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Pivot -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {V D T U W R : ι → ℝ} {A : ∀ i, Fin (N i) → ℝ} {H m : ℝ}

structure Moments (l : Filter ι) (N : ι → ℕ) (X V D T U : ι → ℝ) (m : ℝ) : Prop where
  v : Tendsto (fun i => V i/(N i:ℝ)) l (𝓝 1)
  d : Tendsto (fun i => D i/(N i:ℝ)) l (𝓝 m)
  gap : Tendsto (fun i => (T i-V i)/X i) l (𝓝 0)
  u : Tendsto (fun i => U i/(N i:ℝ)) l (𝓝 m)

def Reduced (l : Filter ι) (N : ι → ℕ) (X : ι → ℝ) (H : ℝ)
    (V D T U W R : ι → ℝ) (A : ∀ i, Fin (N i) → ℝ) :=
  ∀ᶠ i in l, Reduction (N i) (X i) H (V i) (D i) (T i) (U i) (W i) (R i) (A i)

theorem root_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) :
    Tendsto (fun i => (V i-R i)/X i) l (𝓝 m) := by
  have sm := h.x_small.mul_const (H^2)
  rw [zero_mul] at sm
  have conv : Tendsto (fun i => ((V i-R i)/X i)*(V i/(N i:ℝ))) l (𝓝 m) := by
    apply near_limit g.d sm
    filter_upwards [r,h.pos,h.x_top.eventually (eventually_gt_atTop 0)] with i a b x
    have np := b.1
    rw [show (V i-R i)/X i*(V i/(N i:ℝ))-D i/N i =
        -(R i*V i-(V i^2-X i*D i))/(X i*N i) by field_simp;ring,
      abs_div,abs_neg,abs_of_nonneg a.error.1,abs_of_pos (mul_pos x np)]
    apply (div_le_div_of_nonneg_right a.error.2 (mul_pos x np).le).trans_eq
    field_simp;ring
  have lim := conv.div g.v one_ne_zero
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards [g.v.eventually (lt_mem_nhds zero_lt_one)] with i a
  exact mul_div_cancel_right₀ _ (ne_of_gt a)

theorem leading_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) :
    Tendsto (fun i => R i/(N i:ℝ)) l (𝓝 1) := by
  have z := g.v.sub ((root_limit h g r).mul h.x_small)
  rw [mul_zero,sub_zero] at z
  apply z.congr'
  filter_upwards [h.pos,h.x_top.eventually (eventually_gt_atTop 0)] with i b x
  have np := b.1
  field_simp

theorem coefficient_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) :
    Tendsto (fun i => X i*H/R i) l (𝓝 0) := by
  have z := (h.x_small.mul_const H).div (leading_limit h g r) one_ne_zero
  rw [zero_mul,zero_div] at z
  apply z.congr'
  filter_upwards [h.pos,r] with i b a
  have np := b.1
  have lp := a.pos
  dsimp;field_simp

end SelfNormalized.WildCube.Cone
end
end

/-! ## Expansion -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {V D T U W R : ι → ℝ} {A : ∀ i, Fin (N i) → ℝ} {H m : ℝ}

theorem excess_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) :
    Tendsto (fun i => (X i-moment (A i) 1)/scale N P i) l (𝓝 (-4*m)) := by
  have a := root_limit h g r
  have z := (((a.div_atTop h.x_top).sub (g.gap.add a)).mul (h.radius.pow 2)).div
    (leading_limit h g r) one_ne_zero
  rw [show (0-(0+m))*2^2/1 = -4*m by ring] at z
  apply z.congr'
  filter_upwards [h.pos,h.x_top.eventually (eventually_gt_atTop 0),r] with i b x e
  have np := b.1
  have y := b.2.1
  have lp := e.pos
  have eq := (eq_div_iff lp.ne').mpr ((mul_comm _ _).trans e.first)
  rw [eq]
  change _ = (X i-_) / ((size P i)^2 / (N i:ℝ))
  field_simp
  ring

theorem square_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) :
    Tendsto (fun i => moment (A i) 2/scale N P i) l (𝓝 (4*m)) := by
  have a := root_limit h g r
  have k := leading_limit h g r
  have z := (((((a.mul (g.v.add k)).sub (g.d.const_mul 2)).div_atTop h.x_top).add g.u).mul
    (h.radius.pow 2)).div (k.pow 2) (by norm_num)
  rw [show (0+m)*2^2/1^2 = 4*m by ring] at z
  apply z.congr'
  filter_upwards [h.pos,h.x_top.eventually (eventually_gt_atTop 0),r] with i b x e
  have np := b.1
  have y := b.2.1
  have lp := e.pos
  have eq := (eq_div_iff (pow_ne_zero 2 lp.ne')).mpr ((mul_comm _ _).trans e.second)
  rw [eq]
  change _ = _ / ((size P i)^2 / (N i:ℝ))
  field_simp
  ring

def coefficient (m c : ℝ) := (c^2-2*c)*m

theorem log_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) (c : ℝ) (cp : 0 ≤ c) :
    Tendsto (fun i => logTilt (X i) c (A i)/scale N P i) l (𝓝 (coefficient m c)) := by
  have k := coefficient_limit h g r
  have t1 := excess_limit h g r
  have t2 := square_limit h g r
  have z := ((t1.const_mul c).div_const 2).add ((t2.const_mul (c^2)).div_const 4)
  rw [show c*(-4*m)/2+c^2*(4*m)/4 = coefficient m c by unfold coefficient;ring] at z
  have p := (k.const_mul (c^3)).mul t2
  rw [mul_zero,zero_mul] at p
  apply near_limit z p
  have small := k.const_mul c
  rw [mul_zero] at small
  filter_upwards [r,h.pos,small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i e a b
  have u := tilt_price (x:=X i) cp e.bounded (le_of_lt b)
  have sp := a.2.2
  have v := div_le_div_of_nonneg_right u sp.le
  rw [←abs_of_pos sp] at v
  rw [←abs_div, abs_of_pos sp] at v
  convert v using 1
  · congr 1
    ring
  · ring

theorem exp_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) (c : ℝ) (cp : 0 ≤ c) :
    Tendsto (fun i => (exp (logTilt (X i) c (A i))-1)/scale N P i) l (𝓝 (coefficient m c)) :=
  scaled_exp (h.pos.mono fun _ z => z.2.2) h.s_zero (log_limit h g r c cp)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Convergence -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {V D T U W R : ι → ℝ} {A : ∀ i, Fin (N i) → ℝ} {H m : ℝ}

theorem Regime.p_top (h : Regime l N P X J) :
    Tendsto (fun i => (P i:ℝ)) l atTop := by
  apply tendsto_atTop_mono _ h.log_top
  intro i
  unfold size
  by_cases p : (P i:ℝ) = 0
  · simp [p]
  exact (log_le_sub_one_of_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm p))).trans
    (sub_le_self _ zero_le_one)

theorem Regime.h_zero (h : Regime l N P X J) :
    Tendsto (fun i => 4*hazard (X i)) l (𝓝 0) := by
  have t := (h.density.div_atTop h.p_top).const_mul 2
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [h.p_top.eventually (eventually_gt_atTop 0)] with i p
  change 2*((P i:ℝ)*(2*hazard (X i))/P i) = _
  rw [mul_div_cancel_left₀ _ (ne_of_gt p)];ring

theorem diff_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) (c : ℝ) (cp : 0 ≤ c) :
    Tendsto (fun i => difference (X i) c (A i)/scale N P i) l
      (𝓝 (coefficient m (2*c) - 2*coefficient m c)) := by
  apply ((exp_limit h g r (2*c) (by positivity)).sub ((exp_limit h g r c cp).const_mul 2)).congr'
  filter_upwards with i
  unfold difference
  ring

theorem charge_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) :
    Tendsto (fun i => (P i:ℝ)*charge (X i) (A i)/scale N P i) l (𝓝 0) := by
  have k : Tendsto (fun i => exp (logTilt (X i) 6 (A i))) l (𝓝 1) := by
    have t := ((exp_limit h g r 6 (by norm_num)).mul h.s_zero).add_const 1
    rw [mul_zero,zero_add] at t
    apply t.congr'
    filter_upwards [h.pos] with i b
    rw [div_mul_cancel₀ _ b.2.2.ne',sub_add_cancel]
  have u := (diff_limit h g r 1 zero_le_one).add (diff_limit h g r (1/2) (by norm_num))
  have v := ((h.density.div_atTop h.x_top).const_mul 4).mul u
  have w := (h.rare.mul (h.h_zero.const_add 1)).mul k
  simp only [mul_zero,zero_mul] at v w
  have z := v.add w
  rw [zero_add] at z
  apply z.congr'
  filter_upwards with i
  unfold charge
  ring

theorem tail_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : Reduced l N X H V D T U W R A) :
    Tendsto (fun i => (P i:ℝ)*(W i-tail (X i))/scale N P i) l (𝓝 (-(J*m))) := by
  have t := h.density.mul (exp_limit h g r 1 zero_le_one)
  rw [show J*coefficient m 1 = -(J*m) by unfold coefficient;ring] at t
  apply near_limit t (charge_limit h g r)
  filter_upwards [r,h.pos,h.x_top.eventually (eventually_gt_atTop 0)] with i a b x
  have c := tail_bound (fun j => (a.bounded j).1) x
  rw [←a.exact_tail] at c
  have scale_pos := b.2.2
  have e := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (P i))) scale_pos.le
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (P i)),←abs_mul,←abs_of_pos scale_pos,←abs_div] at e
  conv_rhs at e => rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos scale_pos]
  convert e using 1
  congr 1
  ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Wild -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {V D T U W R : ι → ℝ} {A : ∀ i, Fin (N i) → ℝ} {H m : ℝ}

theorem cone_limit (h : Regime l N P X J) (g : Moments l N X V D T U m)
    (r : ∀ᶠ i in l, ∃ b a, Reduction (N i) (X i) H (V i) (D i) (T i) (U i) (W i) b a) :
    Tendsto (fun i => (P i:ℝ)*(W i-tail (X i))/scale N P i) l (𝓝 (-(J*m))) := by
  classical
  have ex (i : ι) : ∃ (b : ℝ) (a : Fin (N i) → ℝ),
      (∃ y z, Reduction (N i) (X i) H (V i) (D i) (T i) (U i) (W i) y z) →
      Reduction (N i) (X i) H (V i) (D i) (T i) (U i) (W i) b a := by
    by_cases e : ∃ y z, Reduction (N i) (X i) H (V i) (D i) (T i) (U i) (W i) y z
    · obtain ⟨y,z,hy⟩ := e
      exact ⟨y,z,fun _ => hy⟩
    exact ⟨0,0,fun q => (e q).elim⟩
  choose b a e using ex
  exact tail_limit (R:=b) (A:=a) (H:=H) h g (r.mono fun i k => e i k)

theorem Regime.large (h : Regime l N P X J) {V : ι → ℝ}
    (v : Tendsto (fun i => V i/(N i:ℝ)) l (𝓝 1)) (H : ℝ) :
    ∀ᶠ i in l, X i * H < V i := by
  have s := h.x_small.mul_const H
  rw [zero_mul] at s
  filter_upwards [h.pos,s.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    v.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with i a b c
  by_contra! k
  have cmp := div_le_div_of_nonneg_right k a.1.le
  rw [mul_div_right_comm] at cmp
  exact (not_lt.mpr cmp) (lt_trans b c)

theorem sphere_limit {t : ι → ℝ} (h : Regime l N P (fun i => t i^2) J)
    (ok : ∀ᶠ i in l, 0 ≤ t i) :
    Tendsto (fun i => (P i:ℝ)*((1-sphereMass (N i) (t i))-tail (t i^2))/scale N P i)
      l (𝓝 (-(J*1))) := by
  let f := fun i => (N i:ℝ)
  have lim : Tendsto (fun i => f i/(N i:ℝ)) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.pos] with i a
    exact (div_self a.1.ne').symm
  have g : Moments l N (fun i => t i^2) f f f f 1 :=
    ⟨lim,lim,by simp [tendsto_const_nhds],lim⟩
  apply cone_limit (H:=1) h g
  filter_upwards [h.large lim 1,ok,h.pos] with i a b z
  letI : NeZero (N i) := ⟨by exact_mod_cast z.1.ne'⟩
  rw [mul_one] at a
  exact original_reduction (N i) b a

theorem relative_tail {t : ι → ℝ} {w : ∀ i, Fin (N i) → ℝ}
    (h : Regime l N P (fun i => t i^2) J)
    (ok : ∀ᶠ i in l, 0 ≤ t i) (bd : ∀ᶠ i in l, ∀ j, |w i j| ≤ B)
    (g : Moments l N (fun i => t i^2) (fun i => varianceW (w i)) (fun i => dirW (w i))
      (fun i => traceW (w i)) (fun i => trace2W (w i)) m) :
    Tendsto (fun i => (P i:ℝ)*(sphereMass (N i) (t i)-q (t i) (w i))/scale N P i)
      l (𝓝 ((1-m)*J)) := by
  have k := cone_limit (H:=B^2) (W:=fun i => 1-q (t i) (w i)) h g (by
    filter_upwards [h.large g.v (B^2),ok,bd,h.pos] with i a b d z
    letI : NeZero (N i) := ⟨by exact_mod_cast z.1.ne'⟩
    exact weighted_reduction _ d b a)
  have f := k.sub (sphere_limit h ok)
  rw [show -(J*m) - -(J*1) = (1-m)*J by ring] at f
  apply f.congr'
  filter_upwards with i
  ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Ranks -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

open EmpiricalCube ScalarEdgeworth CriticalProducts
variable {t : ι → ℝ} {a : ℝ}

theorem normal_power (p : ℕ) {t : ℝ} (tp : 0 ≤ t) :
    referenceCDF p t = (1-tail (t^2))^p := by
  let A := {z : ℝ | t^2 < z^2}
  have m : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have eq : cube (p:=p) t = Set.univ.pi (fun _ => Aᶜ) := by
    ext z
    have e (i) : (z i)^2 ≤ t^2 ↔ |z i| ≤ t := by
      rw [←sq_le_sq₀ (abs_nonneg (z i)) tp,sq_abs]
    simp only [cube,mem_setOf_eq,mem_univ_pi,A,mem_compl_iff,not_lt,e]
  rw [referenceCDF,eq]
  have h : (iidNormal p).real (univ.pi (fun _ => Aᶜ)) = (normalRef.real Aᶜ)^p := by
    simp [iidNormal,Measure.pi_pi,measureReal_def]
  rw [h,measureReal_compl m,measureReal_univ_eq_one]
  rfl

theorem rare_power {u : ι → ℝ} (pt : Tendsto (fun i => (P i:ℝ)) l atTop)
    (u0 : ∀ᶠ i in l, 0 ≤ u i) (ap : 0 < a)
    (lim : Tendsto (fun i => u i ^ P i) l (𝓝 a)) :
    Tendsto (fun i => (P i:ℝ)*(1-u i)) l (𝓝 (log (1/a))) := by
  have pp := pt.eventually (eventually_gt_atTop 0)
  have up : ∀ᶠ i in l, 0 < u i := by
    filter_upwards [u0,pp,lim.eventually (lt_mem_nhds ap)] with i b p k
    have pn : 0 < P i := by exact_mod_cast p
    exact b.lt_of_ne (fun e => by simp [←e,zero_pow pn.ne'] at k)
  have z : Tendsto (fun i => -(P i:ℝ)*log (u i)) l (𝓝 (-log a)) := by
    apply (lim.log ap.ne').neg.congr'
    filter_upwards with i
    rw [Real.log_pow,neg_mul]
  have one : Tendsto u l (𝓝 1) := by
    have r := (Real.continuous_exp.tendsto _).comp (z.neg.div_atTop pt)
    rw [exp_zero] at r
    apply r.congr'
    filter_upwards [pp,up] with i h g
    simp only [Function.comp_apply,Pi.neg_apply,neg_mul,neg_neg,mul_div_cancel_left₀ _ (ne_of_gt h),exp_log g]
  rw [one_div,log_inv]
  have left := z.mul one
  rw [mul_one] at left
  apply left.squeeze' z
  · filter_upwards [up] with i y
    have k := log_le_sub_one_of_pos (inv_pos.mpr y)
    rw [log_inv] at k
    have m := mul_le_mul_of_nonneg_right k y.le
    rw [sub_mul,inv_mul_cancel₀ y.ne',one_mul] at m
    simpa only [neg_mul,mul_neg,mul_assoc] using mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (P i))
  filter_upwards [up] with i y
  have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos y) (Nat.cast_nonneg (α:=ℝ) (P i))
  linarith only [k]

theorem tail_density (pt : Tendsto (fun i => (P i:ℝ)) l atTop)
    (ok : ∀ᶠ i in l, 0 ≤ t i)
    (lim : Tendsto (fun i => (P i:ℝ)*tail (t i^2)) l (𝓝 J)) :
    Tendsto t l atTop ∧
    Tendsto (fun i => (P i:ℝ)*(2*hazard (t i^2))) l (𝓝 J) := by
  have tt : Tendsto t l atTop := by
    have z := lim.div_atTop pt
    apply tendsto_atTop.2
    intro A
    let b := max 0 A
    have pos : 0 < tail (b^2) := by
      rw [tail_eq (sq_nonneg _),bell,sqrt_sq (le_max_left ..)]
      exact mul_pos (by norm_num) (gaussian_survival_pos b)
    filter_upwards [z.eventually (gt_mem_nhds pos),pt.eventually (eventually_gt_atTop 0),ok]
      with i k p h
    rw [mul_div_cancel_left₀ _ (ne_of_gt p)] at k
    by_contra! g
    have s := pow_le_pow_left₀ h (g.le.trans (le_max_right 0 A)) 2
    exact (not_le.mpr k) (measureReal_mono (fun x hx => lt_of_le_of_lt s hx))
  refine ⟨tt,?_⟩
  have h := lim.mul (gaussian_mills.comp tt)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [ok] with i tp
  let z := survival (gaussianReal 0 1) (t i)
  have zp : 0 < z := gaussian_survival_pos _
  simp only [Function.comp_apply,tail_eq (sq_nonneg _),bell,hazard,sqrt_sq tp]
  change (P i:ℝ)*(2*z) * (density (t i)/t i/z) = _
  rw [mul_assoc,mul_assoc,mul_div_cancel₀ _ zp.ne']

end SelfNormalized.WildCube.Cone
end
end

/-! ## Radius -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

open ScalarEdgeworth
variable {t : ι → ℝ}

def prefactor := 2*(√(2*π))⁻¹
theorem pre_pos : 0 < prefactor := by unfold prefactor;positivity

theorem density_at {y : ℝ} (pos : 0 < y) :
    2*hazard (y^2) = prefactor*exp (-y^2/2)/y := by
  rw [hazard,sqrt_sq pos.le,density_closed,prefactor];ring

theorem density_radius (tt : Tendsto t l atTop) (pt : Tendsto (fun i => (P i:ℝ)) l atTop)
    (jp : 0 < J) (den : Tendsto (fun i => (P i:ℝ)*(2*hazard (t i^2))) l (𝓝 J)) :
    Tendsto (fun i => t i^2 / size P i) l (𝓝 2) := by
  have sqt : Tendsto (fun i => t i^2) l atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tt
  have lg : Tendsto (fun i => log (t i)/t i^2) l (𝓝 0) := by
    have x := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < (↑(2:ℕ):ℝ))).tendsto_div_nhds_zero.comp tt
    simpa only [Function.comp_def,rpow_natCast] using x
  have lead : Tendsto (fun i => size P i/t i^2) l (𝓝 (1/2)) := by
    have f := (((den.log jp.ne').sub_const (log prefactor)).div_atTop sqt).add lg
    have k := f.add_const (1/2)
    rw [zero_add,zero_add] at k
    apply k.congr'
    filter_upwards [tt.eventually (eventually_gt_atTop 0),pt.eventually (eventually_gt_atTop 0)]
      with i a b
    have c := pre_pos
    rw [density_at a,log_mul (ne_of_gt b) (by positivity),log_div (by positivity) (ne_of_gt a),
      log_mul c.ne' (exp_pos _).ne',log_exp,size]
    field_simp
    ring
  have g := lead.inv₀ (by norm_num)
  simpa only [inv_div,one_div,inv_inv] using g

theorem rare_limit (tt : Tendsto t l atTop)
    (ltop : Tendsto (size P) l atTop)
    (np : ∀ᶠ i in l, 0 < (N i:ℝ) ∧ (N i:ℝ) ≤ (P i:ℝ))
    (den : Tendsto (fun i => (P i:ℝ)*(2*hazard (t i^2))) l (𝓝 J))
    (rad : Tendsto (fun i => t i^2 / size P i) l (𝓝 2)) :
    Tendsto (fun i => (P i:ℝ)*exp (-(t i^2))/scale N P i) l (𝓝 0) := by
  have h := (((den.pow 2).mul rad).div_const (prefactor^2)).div_atTop ltop
  apply squeeze_zero' _ _ h
  · filter_upwards [np,ltop.eventually (eventually_gt_atTop 0)] with i b c
    have sp : 0 < scale N P i := div_pos (sq_pos_of_pos c) b.1
    positivity
  filter_upwards [np,ltop.eventually (eventually_gt_atTop 0),tt.eventually (eventually_gt_atTop 0)]
    with i b c u
  have cp := pre_pos
  have a := b.1
  have pp := a.trans_le b.2
  rw [density_at u]
  have e : exp (-(t i^2)) = exp (-t i^2/2)^2 := by
    rw [sq (exp _),←exp_add];congr 1;ring
  change (P i:ℝ)*exp (-(t i^2)) / ((size P i)^2 / (N i:ℝ)) ≤ _
  rw [e]
  apply le_trans (b:= (P i:ℝ) * exp (-(t i)^2/2)^2 * (P i:ℝ) / (size P i)^2)
  · rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b.2 (by positivity)) (by positivity)
  apply le_of_eq
  field_simp
  ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Regime Proof -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

open EmpiricalCube
variable {t : ι → ℝ} {a : ℝ} {γ : ℝ}

theorem rank_regime (nt : Tendsto N l atTop)
    (np : ∀ᶠ i in l, (N i:ℝ) ≤ (P i:ℝ)) (sm : Tendsto (scale N P) l (𝓝 0))
    (ap : 0 < a) (au : a < 1) (obs : Tendsto (fun i => observedCDF (N i) (P i) (t i)) l (𝓝 a)) :
    (∀ᶠ i in l, 0 ≤ t i) ∧ Regime l N P (fun i => t i^2) (log (1/a)) := by
  have n0 : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp nt
  have pt : Tendsto (fun i => (P i:ℝ)) l atTop := tendsto_atTop_mono' l np n0
  have lt : Tendsto (size P) l atTop := Real.tendsto_log_atTop.comp pt
  have nn := n0.eventually (eventually_gt_atTop 0)
  have pp := pt.eventually (eventually_gt_atTop 0)
  have ok : ∀ᶠ i in l, 0 ≤ t i := by
    filter_upwards [obs.eventually (lt_mem_nhds ap),pp] with i b p
    letI : NeZero (P i) := ⟨by exact_mod_cast p.ne'⟩
    by_contra! bad
    have eq : cube (p:=P i) (t i) = ∅ := by
      ext z
      exact iff_of_false (fun k => (not_le.mpr bad) ((abs_nonneg _).trans (k 0))) id
    simp [observedCDF,eq,rectangleMass] at b
  have lim : Tendsto (fun i => (1-tail (t i^2))^(P i)) l (𝓝 a) := by
    have z := sm.const_mul (4*gaussianRectangleConstant)
    rw [mul_zero] at z
    apply near_limit obs z
    filter_upwards [nn,pp,ok,lt.eventually (eventually_ge_atTop 1)] with i n p y u
    rw [←normal_power (P i) y,abs_sub_comm]
    have e : |observedCDF (N i) (P i) (t i)-referenceCDF (P i) (t i)| ≤
        gaussianRectangleConstant*(ell (P i))^2/(N i:ℝ) :=
      gaussian_all_rectangles_log_squared (by exact_mod_cast n) (by exact_mod_cast p) (cube_rectangle _)
    have w : (ell (P i))^2 ≤ (2*size P i)^2 := by
      change (1+size P i)^2 ≤ _
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    apply e.trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w gaussianRectangleConstant_pos.le)
      n.le).trans_eq
    change _ = 4*gaussianRectangleConstant*((size P i)^2/(N i:ℝ))
    ring
  have a0 : 0 < log (1/a) := Real.log_pos ((one_lt_div ap).mpr au)
  have pr := rare_power (u:=fun i => 1-tail (t i^2)) pt
    (Eventually.of_forall fun i => sub_nonneg.mpr (show tail (t i^2) ≤ 1 from measureReal_le_one)) ap lim
  simp only [sub_sub_cancel] at pr
  obtain ⟨tt,den⟩ := tail_density pt ok pr
  have rad := density_radius tt pt a0 den
  exact ⟨ok,n0,lt,sm,rad,den,rare_limit tt lt (nn.and np) den rad⟩

def dimensions (γ : ℝ) (N : ι → ℕ) := fun i => gaussianDimension γ (N i)
theorem dimension_scale (nt : Tendsto N l atTop) (gp : 0 < γ) (gu : γ < 1/2) :
    Tendsto (scale N (dimensions γ N)) l (𝓝 0) ∧
      (∀ᶠ i in l, (N i:ℝ) ≤ (dimensions γ N i:ℝ)) := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [nt.eventually (small_scale gp gu (half_pos ep))] with i b
    rw [Real.dist_eq,sub_zero,abs_of_nonneg
      (by unfold scale sharpScale;positivity : 0 ≤ scale N (dimensions γ N) i)]
    exact lt_of_le_of_lt b (half_lt_self ep)
  filter_upwards [nt.eventually (large_log gp 1),nt.eventually (eventually_ge_atTop 1)] with i g hn
  exact (log_le_log_iff (by exact_mod_cast hn : 0 < (N i:ℝ))
    (by exact_mod_cast gaussianDimension_pos γ (N i))).mp (by rwa [one_mul] at g)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Weight Scale -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def width (D : ℝ) (n : ℕ) := √(32*D^2*log n/(n:ℝ))
theorem width_eq (D : ℝ) (n : ℕ) (np : 1 ≤ (n:ℝ)) :
    (n:ℝ)*(width D n)^2 = 32*D^2*log n := by
  have lp := log_nonneg np
  have nz := zero_lt_one.trans_le np
  rw [width,sq_sqrt (by positivity),mul_div_cancel₀ _ nz.ne']

theorem log_small {γ : ℝ} (gp : 0 < γ) :
    Tendsto (fun n : ℕ => log n/(n:ℝ)^γ) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop gp).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem width_limit (D : ℝ) : Tendsto (width D) atTop (𝓝 0) := by
  have z := ((log_small zero_lt_one).const_mul (32*D^2)).sqrt
  rw [mul_zero,sqrt_zero] at z
  apply z.congr'
  filter_upwards with n
  rw [width,Real.rpow_one,←mul_div_assoc]

theorem width_log {γ : ℝ} (gp : 0 < γ) :
    Tendsto (fun n : ℕ => log n/log (gaussianDimension γ n)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (log_small gp)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (log_nonneg (by exact_mod_cast hn)) (log_nonneg (by exact_mod_cast gaussianDimension_pos γ n))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have e := Real.log_le_log (exp_pos _) (Nat.le_ceil (exp ((n:ℝ)^γ)))
  rw [log_exp] at e
  change _ / log (⌈exp ((n:ℝ)^γ)⌉₊ : ℝ) ≤ _
  gcongr

def average (w : Fin n → ℝ) (k : ℕ) := moment w k / n
def target (ν : ProbabilityMeasure ℝ) (k : ℕ) := ∫ x, x^k ∂(ν : Measure ℝ)
def weightD (ν : ProbabilityMeasure ℝ) (B : ℝ) (k : ℕ) := 1+|B|^k+|target ν k|
def fail (ν : ProbabilityMeasure ℝ) (B : ℝ) (n k : ℕ) :=
  {w : Fin n → ℝ | width (weightD ν B k) n < |average w k - target ν k|}

theorem fail_meas (ν : ProbabilityMeasure ℝ) (B : ℝ) (n k : ℕ) :
    MeasurableSet (fail ν B n k) :=
  measurableSet_lt measurable_const (by unfold average moment; fun_prop)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Weight Prob -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem bad_moment (h : matching ν B) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (weights ν n).real (fail ν B n k) ≤ 2/(n:ℝ)^2 := by
  let μ := (ν : Measure ℝ)
  let a := target ν k
  let D := 1+|B|^k+|a|
  have dp : 1 ≤ D := by unfold D;linarith [pow_nonneg (abs_nonneg B) k,abs_nonneg a]
  have d1 := zero_lt_one.trans_le dp
  let f := fun x : ℝ => x^k-a
  have mf : Measurable f := by unfold f;fun_prop
  have bound : ∀ᵐ x ∂μ, |x^k| ≤ |B|^k := by
    filter_upwards [h.2.1] with x b
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (b.trans (le_abs_self B)) _
  have maxf : ∀ᵐ x ∂μ, |f x| ≤ D := by
    filter_upwards [bound] with x b
    exact (abs_sub ..).trans (add_le_add
      (b.trans (le_add_of_nonneg_left zero_le_one)) le_rfl)
  have fi : Integrable (fun x => x^k) μ :=
    (integrable_const (|B|^k)).mono' (by fun_prop) bound
  have mean : (∫ x, f x ∂μ) = 0 := by
    unfold f
    rw [integral_sub fi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    exact sub_self a
  filter_upwards [eventually_ge_atTop 2,
    (width_limit D).eventually (gt_mem_nhds zero_lt_one)] with n hn sm
  have np : 1 < (n:ℝ) := by exact_mod_cast hn
  have nz := zero_lt_one.trans np
  have lp := Real.log_pos np
  have wp : 0 < width D n := by unfold width;positivity
  let c := fun _ : Fin n => width D n
  have cap (i : Fin n) : |c i| ≤ 1 := (abs_of_pos wp).trans_le sm.le
  have eq : ∑ i, (c i)^2 ≤ (32*D^2*log n) := by simpa [c] using (width_eq D n np.le).le
  have h1 := bounded_sum dp ν f mf mean maxf c cap eq
  have h2 := bounded_sum dp ν (fun x => -f x) mf.neg (by rw [integral_neg,mean,neg_zero])
    (maxf.mono fun _ b => by rwa [abs_neg]) c cap eq
  have b : exp (-((32*D^2*log n)/(16*D^2))) ≤ 1/(n:ℝ)^2 := by
    rw [one_div,show ((n:ℝ)^2)⁻¹ = exp (-log ((n:ℝ)^2)) by rw [exp_neg,exp_log (pow_pos nz 2)],log_pow]
    apply exp_le_exp.mpr
    apply neg_le_neg
    rw [le_div_iff₀ (by positivity : 0 < 16*D^2)]
    norm_num
    linarith
  rw [show 2/(n:ℝ)^2 = 1/(n:ℝ)^2 + 1/(n:ℝ)^2 by ring]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add (h1.trans b) (h2.trans b)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  have e : ∑ i, c i*f (w i) = (width D n * n)*(average w k-a) := by
    simp only [c,f,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,average,moment]
    field_simp;ring
  change width D n < |average w k-a| at hw
  simp only [mem_union,mem_setOf_eq,mul_neg,Finset.sum_neg_distrib,e]
  have u := mul_lt_mul_of_pos_left hw (mul_pos wp nz)
  rw [←abs_of_pos (mul_pos wp nz),←abs_mul,abs_of_pos (mul_pos wp nz),
    show width D n*n*width D n = (32*D^2*log n) by rw [←width_eq D n np.le];ring] at u
  rcases lt_abs.mp u with x|x
  · exact Or.inl ((half_le_self (mul_nonneg (by positivity) lp.le)).trans x.le)
  exact Or.inr ((half_le_self (mul_nonneg (by positivity) lp.le)).trans x.le)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Good -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

open OrdinaryWildThreeHalves.Move (support_null transfer_weight violation)

def exceptional (ν : ProbabilityMeasure ℝ) (B : ℝ) (n : ℕ) :=
  violation n B ∪ ⋃ k : Fin 4, fail ν B n (k.val + 1)

theorem exceptional_meas (ν : ProbabilityMeasure ℝ) (B : ℝ) (n : ℕ) :
    MeasurableSet (exceptional ν B n) := by
  have m : MeasurableSet {w : Fin n → ℝ | ∀ i, |w i| ≤ B} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  exact m.compl.union (MeasurableSet.iUnion fun i => fail_meas _ _ _ _)

theorem exceptional_size (h : matching ν B) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (weights ν n).real (exceptional ν B n) ≤
      δ*(1/(n:ℝ)) := by
  have m : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4,
      (weights ν n).real (fail ν B n (i.val+1)) ≤ 2/(n:ℝ)^2 :=
    eventually_all.mpr (fun i => bad_moment h (i.val+1))
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [m,nt.eventually (eventually_ge_atTop (8/δ)),eventually_ge_atTop 1] with n b c k
  have np : 0 < (n:ℝ) := by exact_mod_cast k
  have z : (weights ν n).real (violation n B) = 0 := support_null ν (transfer_weight h) n
  apply (measureReal_union_le ..).trans
  rw [z,zero_add]
  apply ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun i _ => b i))).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have w := (div_le_iff₀ dp).mp c
  field_simp
  rw [show 4*2/(n:ℝ)^2 = (8/n)/n by rw [sq,←div_div];norm_num]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ np).mpr (by linarith only [w])) np.le

theorem exceptional_bound (h : matching ν B) {δ γ : ℝ} (dp : 0 < δ) (gp : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, (weights ν n).real (exceptional ν B n) ≤
      δ*sharpScale n (gaussianDimension γ n) := by
  filter_upwards [exceptional_size h dp,eventually_ge_atTop 1] with n s hn
  exact s.trans (mul_le_mul_of_nonneg_left (scale_floor gp n hn) dp.le)

variable {w : ∀ i, Fin (N i) → ℝ}

theorem average_limit (nt : Tendsto N l atTop)
    (ok : ∀ᶠ i in l, w i ∉ exceptional ν B (N i))
    (k : ℕ) (low : 1 ≤ k) (high : k ≤ 4) :
    Tendsto (fun i => average (w i) k) l (𝓝 (target ν k)) := by
  apply near_limit tendsto_const_nhds ((width_limit (weightD ν B k)).comp nt)
  filter_upwards [ok] with i h
  have e : w i ∉ fail ν B (N i) k := by
    intro b
    exact h (Or.inr (mem_iUnion.mpr ⟨⟨k-1,by omega⟩,
      by simpa only [Nat.sub_add_cancel low] using b⟩))
  exact le_of_not_gt e

theorem mean_price (ok : ∀ᶠ i in l, w i ∉ exceptional ν B (N i))
    (hm : matching ν B) (nt : Tendsto N l atTop) :
    ∀ᶠ i in l, (N i:ℝ)*(average (w i) 1)^2 ≤ 32*(weightD ν B 1)^2*log (N i) := by
  filter_upwards [ok,nt.eventually (eventually_ge_atTop 1)] with i h hn
  have e : |average (w i) 1-target ν 1| ≤ width (weightD ν B 1) (N i) :=
    le_of_not_gt fun b => h (Or.inr (mem_iUnion.mpr ⟨(0:Fin 4),b⟩))
  have a : target ν 1 = 0 := by simpa [target] using hm.2.2.1
  rw [a,sub_zero] at e
  rw [←width_eq _ _ (by exact_mod_cast hn : 1 ≤ (N i:ℝ)),←sq_abs (average (w i) 1)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) e 2) (Nat.cast_nonneg _)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Fit -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {w : ∀ i, Fin (N i) → ℝ} {γ : ℝ}

theorem mean_negligible (nt : Tendsto N l atTop) (gp : Tendsto (fun i => log (N i)/size P i) l (𝓝 0)) (h : matching ν B)
    (reg : Regime l N P X J)
    (ok : ∀ᶠ i in l, w i ∉ exceptional ν B (N i)) :
    Tendsto (fun i => (N i:ℝ)*(average (w i) 1)^2 / X i) l (𝓝 0) := by
  have e := (gp.const_mul (32*(weightD ν B 1)^2)).div reg.radius (by norm_num)
  rw [mul_zero,zero_div] at e
  apply squeeze_zero' _ _ e
  · filter_upwards [reg.x_top.eventually (eventually_gt_atTop 0)] with i x
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) x.le
  filter_upwards [mean_price ok h nt,reg.x_top.eventually (eventually_gt_atTop 0),reg.pos]
    with i a x b
  apply (div_le_div_of_nonneg_right a x.le).trans_eq
  have lp := b.2.1
  change 32*(weightD ν B 1)^2*log (N i) / X i =
    (32*(weightD ν B 1)^2*(log (N i)/size P i))/(X i/size P i)
  field_simp

theorem good_moments (nt : Tendsto N l atTop) (gp : Tendsto (fun i => log (N i)/size P i) l (𝓝 0)) (h : matching ν B)
    (reg : Regime l N P X J)
    (ok : ∀ᶠ i in l, w i ∉ exceptional ν B (N i)) :
    Moments l N X (fun i => varianceW (w i)) (fun i => dirW (w i))
      (fun i => traceW (w i)) (fun i => trace2W (w i)) (fourthWeight ν) := by
  have a := average_limit nt ok 1 (by decide) (by decide)
  have b := average_limit nt ok 2 (by decide) (by decide)
  have c := average_limit nt ok 3 (by decide) (by decide)
  have d := average_limit nt ok 4 (by decide) (by decide)
  rw [show target ν 1 = 0 by simpa [target] using h.2.2.1] at a
  rw [show target ν 2 = 1 from h.2.2.2.1] at b
  rw [show target ν 4 = fourthWeight ν from rfl] at d
  have n0 : Tendsto (fun i => 1/(N i:ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop reg.n_top
  constructor
  · have f := b.sub (a.pow 2)
    norm_num at f
    apply f.congr'
    filter_upwards [reg.pos] with i z
    have np := z.1
    unfold varianceW average
    field_simp;ring
  · have f := (d.sub ((a.const_mul 2).mul c)).add ((a.pow 2).mul b)
    norm_num at f
    apply f.congr'
    filter_upwards [reg.pos] with i z
    have np := z.1
    unfold dirW offset average
    field_simp;ring
  · have f := (mean_negligible nt gp h reg ok).sub (b.div_atTop reg.x_top)
    rw [sub_zero] at f
    apply f.congr'
    filter_upwards [reg.pos,reg.x_top.eventually (eventually_gt_atTop 0)] with i z x
    have np := z.1
    unfold traceW varianceW average
    field_simp;ring
  · have f := (((n0.const_mul 2).const_sub 1).mul d).add ((b.pow 2).mul n0)
    norm_num at f
    apply f.congr'
    filter_upwards [reg.pos] with i z
    have np := z.1
    unfold trace2W average
    field_simp;ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Trial -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

def atRank (γ a c ε : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  let p := gaussianDimension γ n
  let s := sharpScale n p
  (sphereMass n t)^p = a+a*c*s-2*(ε*s) ∨ (sphereMass n t)^p = a+a*c*s+2*(ε*s)

structure Trial (ν : ProbabilityMeasure ℝ) (B γ a c ε : ℝ) where
  count : ℕ
  threshold : ℝ
  w : Fin count → ℝ
  rank : atRank γ a c ε count threshold
  good : w ∉ exceptional ν B count

variable {γ a c ε : ℝ}

abbrev trials (ν : ProbabilityMeasure ℝ) (B γ a c ε : ℝ) :=
  comap (Trial.count (ν:=ν) (B:=B) (γ:=γ) (a:=a) (c:=c) (ε:=ε)) atTop

theorem trial_observed (gp : 0 < γ) (gu : γ < 1/2) (ep : 0 < ε) :
    Tendsto (fun i : Trial ν B γ a c ε =>
      observedCDF i.count (gaussianDimension γ i.count) i.threshold)
      (trials ν B γ a c ε) (𝓝 a) := by
  let I := Trial ν B γ a c ε
  let f : I → ℕ := Trial.count
  have nt : Tendsto f (trials ν B γ a c ε) atTop := tendsto_comap
  have z := (dimension_scale nt gp gu).1
  have sm := z.const_mul (|a*c|+2*ε)
  rw [mul_zero] at sm
  apply near_limit tendsto_const_nhds sm
  filter_upwards [nt.eventually (eventually_ge_atTop 1)] with i hn
  letI : NeZero (gaussianDimension γ i.count) := ⟨(gaussianDimension_pos γ i.count).ne'⟩
  have s : 0 ≤ sharpScale i.count (gaussianDimension γ i.count) := by unfold sharpScale;positivity
  change |observedCDF i.count (gaussianDimension γ i.count) i.threshold - a| ≤
    (|a*c|+2*ε)*sharpScale i.count (gaussianDimension γ i.count)
  rw [observed_power]
  have k := i.rank
  unfold atRank at k
  dsimp only at k
  change |(sphereMass i.count i.threshold)^(gaussianDimension γ i.count)-a| ≤ _
  rcases k with b|b <;> rw [b] <;> apply abs_le.mpr <;> constructor <;>
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (a*c)) s,
      mul_le_mul_of_nonneg_right (neg_le_abs (a*c)) s,mul_nonneg ep.le s]

def correction (ν : ProbabilityMeasure ℝ) (a : ℝ) := (1-fourthWeight ν)*log (1/a)

theorem trial_limit (h : matching ν B) (gp : 0 < γ) (gu : γ < 1/2)
    (ap : 0 < a) (au : a < 1) (ep : 0 < ε) :
    Tendsto (fun i : Trial ν B γ a c ε =>
      let p := gaussianDimension γ i.count
      (p:ℝ)*(sphereMass i.count i.threshold-q i.threshold i.w)/sharpScale i.count p)
      (trials ν B γ a c ε) (𝓝 (correction ν a)) := by
  let I := Trial ν B γ a c ε
  let f : I → ℕ := Trial.count
  let w := fun i : I => i.w
  have nt : Tendsto f (trials ν B γ a c ε) atTop := tendsto_comap
  obtain ⟨s,d⟩ := dimension_scale nt gp gu
  have good : ∀ᶠ i in trials ν B γ a c ε, w i ∉ exceptional ν B (f i) :=
    Eventually.of_forall fun i => i.good
  have bd : ∀ᶠ i in trials ν B γ a c ε, ∀ j, |w i j| ≤ B := by
    filter_upwards [good] with i k
    exact not_not.mp (fun bad => k (Or.inl bad))
  obtain ⟨ok,reg⟩ := rank_regime (t:=Trial.threshold) nt d s ap au
    (trial_observed gp gu ep)
  exact relative_tail reg ok bd (good_moments nt ((width_log gp).comp nt) h reg good)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Sharp -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem scalar_tail (h : matching ν B) {γ a : ℝ} (gp : 0 < γ) (gu : γ < 1/2)
    (ap : 0 < a) (au : a < 1) :
    ScalarTail ν γ a ((1-fourthWeight ν)*log (1/a)) := by
  intro ε ep δ dp
  let c := correction ν a
  have pass := (Metric.tendsto_nhds.mp (trial_limit (c:=c) h gp gu ap au ep)) δ dp
  rw [trials,eventually_comap] at pass
  filter_upwards [exceptional_bound h dp gp,pass,eventually_ge_atTop 1] with n bad all hn
  let p := gaussianDimension γ n
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sp : 0 < sharpScale n p := (one_div_pos.mpr np).trans_le (scale_floor gp n hn)
  dsimp only
  intro t rank
  refine ⟨exceptional ν B n,exceptional_meas ν B n,bad,?_⟩
  intro w ok
  let i : Trial ν B γ a c ε := ⟨n,t,w,rank,ok⟩
  have q0 := all i rfl
  rw [Real.dist_eq] at q0
  change |(p:ℝ)*(sphereMass n t-q t w)/sharpScale n p-c| < δ at q0
  rw [div_sub' sp.ne',mul_comm (sharpScale n p) c,abs_div,abs_of_pos sp,
    div_lt_iff₀ sp] at q0
  exact q0.le

/-- Signed Gaussian sharpness in Theorem 4.3, for the original single wild
resample with the recomputed denominator. The limit holds on the larger
range 0 < γ < 1/2. -/
theorem signed_limit (h : matching ν B) {γ a : ℝ} (gp : 0 < γ) (gu : γ < 1/2)
    (ap : 0 < a) (au : a < 1) :
    Tendsto (scaledGaussianError ν γ a) atTop
      (𝓝 ((1-fourthWeight ν)*(a*log (1/a)))) := by
  have z := column_of_scalar gp gu (scalar_tail h gp gu ap au)
  rw [show (1-fourthWeight ν)*(a*log (1/a)) = a*((1-fourthWeight ν)*log (1/a)) by ring]
  exact scaled_limit (η:=min a (1-a)) h (lt_min ap (by linarith)) gp gu
    ⟨min_le_left ..,by linarith only [min_le_right a (1-a)]⟩ z

theorem gaussian_limit (h : matching ν B) {β : ℝ} (positive : 0 < η) (bu : β ≤ 1/2) :
    GaussianLimit ν η β := by
  intro γ gp gu a ha
  exact signed_limit h gp (gu.trans_le bu) (positive.trans ha.1) (by linarith [ha.2])

theorem theorem_4_3_single_gaussian {β M κ K b ρ : ℝ}
    (par : Parameters ν B η β M κ K b ρ) : GaussianLimit ν η β :=
  gaussian_limit par.weights par.eta_pos (by linarith [par.beta_lt])

end SelfNormalized.WildCube.Cone
end
end

/-! ## Negative -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- The moment restrictions on the multipliers force a nonvanishing correction. -/
theorem fourth_lower (h : matching ν B) : 2 ≤ fourthWeight ν := by
  let μ := (ν : Measure ℝ)
  have ii (k : ℕ) : Integrable (fun x => x^k) μ := by
    apply (integrable_const (|B|^k)).mono' (by fun_prop)
    filter_upwards [h.2.1] with x b
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (b.trans (le_abs_self B)) _
  have i1 : Integrable (fun x => x) μ := by simpa using ii 1
  have i3 := (ii 3).const_mul (2:ℝ)
  have i0 := i1.const_mul (2:ℝ)
  have pos : 0 ≤ ∫ x, x^4 - 2*x^3 - x^2 + 2*x + 1 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ x^4 - 2*x^3 - x^2 + 2*x + 1
    linarith only [sq_nonneg (x^2-x-1)]
  have i4 : Integrable (fun x => x^4-2*x^3) μ := (ii 4).sub i3
  have i5 : Integrable (fun x => x^4-2*x^3-x^2) μ := i4.sub (ii 2)
  have i6 : Integrable (fun x => x^4-2*x^3-x^2+2*x) μ := i5.add i0
  rw [integral_add i6 (integrable_const _),
    integral_add i5 i0,
    integral_sub i4 (ii 2),integral_sub (ii 4) i3,
    integral_const_mul,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at pos
  unfold μ at pos
  rw [h.2.2.1,h.2.2.2.1,h.2.2.2.2] at pos
  unfold fourthWeight
  linarith

theorem undercoverage (h : matching ν B) {γ a : ℝ} (gp : 0 < γ) (gu : γ < 1/2)
    (ap : 0 < a) (au : a < 1) :
    ∀ᶠ n in atTop, scaledGaussianError ν γ a n < -(a * log (1/a))/2 := by
  have pos := mul_pos ap (log_pos ((one_lt_div ap).mpr au))
  exact (signed_limit h gp gu ap au).eventually (gt_mem_nhds (by
    linarith only [pos,mul_le_mul_of_nonneg_right (fourth_lower h) pos.le]))

end SelfNormalized.WildCube.Cone
end
end

/-! ## Growth -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

open EmpiricalCube
structure Growth (l : Filter ι) (N P : ι → ℕ) : Prop where
  nt : Tendsto N l atTop
  le : ∀ᶠ i in l, (N i:ℝ) ≤ P i
  sep : Tendsto (fun i => log (N i)/size P i) l (𝓝 0)
  small : Tendsto (scale N P) l (𝓝 0)

theorem Growth.basic (g : Growth l N P) :
    ∀ᶠ i in l, 2 ≤ N i ∧ 0 < (N i:ℝ) ∧ (N i:ℝ) ≤ P i ∧
      1 ≤ size P i ∧ 1/(N i:ℝ) ≤ scale N P i ∧ 0 < scale N P i := by
  have n0 : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp g.nt
  have pt := tendsto_atTop_mono' l g.le n0
  have lt : Tendsto (size P) l atTop := Real.tendsto_log_atTop.comp pt
  filter_upwards [g.nt.eventually (eventually_ge_atTop 2),n0.eventually (eventually_gt_atTop 0),
    g.le,lt.eventually (eventually_ge_atTop 1)] with i it nz u v
  have s : 1/(N i:ℝ) ≤ scale N P i :=
    div_le_div_of_nonneg_right (one_le_pow₀ v) nz.le
  exact ⟨it,nz,u,v,s,(one_div_pos.mpr nz).trans_le s⟩

theorem Growth.tiny (g : Growth l N P) {ε : ℝ} (ep : 0 < ε) (B : ℝ) :
    ∀ᶠ i in l, (decay B (P i))^2 ≤ (ε*scale N P i)^3 := by
  have n0 : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp g.nt
  have d : 0 < exponent B/3 := div_pos (half_pos (slope_pos B)) (by norm_num)
  filter_upwards [g.basic,g.sep.eventually (gt_mem_nhds d),
    n0.eventually (eventually_ge_atTop (1/ε))] with i b lo big
  have nz := b.2.1
  have lp := zero_lt_one.trans_le b.2.2.2.1
  have grow := (div_lt_iff₀ lp).mp lo
  unfold size at grow
  have a : decay B (P i) ≤ (1/(N i:ℝ))^3 := by
    rw [decay,one_div,←exp_log nz,←exp_neg,←exp_nat_mul]
    apply exp_le_exp.mpr
    norm_num; linarith only [grow]
  have sm : 1/(N i:ℝ) ≤ ε := (div_le_iff₀ nz).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ ep).mp big)
  apply (pow_le_pow_left₀ (exp_nonneg _) a 2).trans
  rw [←pow_mul,Nat.mul_comm,pow_mul,sq (1/(N i:ℝ))]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul sm b.2.2.2.2.1 (by positivity) ep.le) _

theorem Growth.floor (g : Growth l N P) (hp : 0 < η) :
    ∀ᶠ i in l, gaussianRectangleConstant*(ell (P i))^2/(N i:ℝ) ≤ η/4 := by
  have z := g.small.const_mul (4*gaussianRectangleConstant)
  rw [mul_zero] at z
  filter_upwards [g.basic,z.eventually (gt_mem_nhds (show 0 < η/4 by positivity))] with i b u
  have hi := b.2.2.2.1
  have w : (ell (P i))^2 ≤ (2*size P i)^2 := by
    change (1+size P i)^2 ≤ _
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  apply le_trans _ u.le
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w gaussianRectangleConstant_pos.le)
    b.2.1.le).trans_eq
  unfold scale size sharpScale
  ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Moving -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {A : ι → ℝ} {a c ε : ℝ}

structure Moving (ν : ProbabilityMeasure ℝ) (B : ℝ) (N P : ι → ℕ) (A : ι → ℝ) (c ε : ℝ) where
  idx : ι
  t : ℝ
  w : Fin (N idx) → ℝ
  good : w ∉ exceptional ν B (N idx)
  rank : let s := scale N P idx
         observedCDF (N idx) (P idx) t = A idx+A idx*c*s-2*(ε*s) ∨
         observedCDF (N idx) (P idx) t = A idx+A idx*c*s+2*(ε*s)

abbrev moving (l : Filter ι) (ν : ProbabilityMeasure ℝ) (B : ℝ) (N P : ι → ℕ)
    (A : ι → ℝ) (c ε : ℝ) :=
  comap (Moving.idx (ν:=ν) (B:=B) (N:=N) (P:=P) (A:=A) (c:=c) (ε:=ε)) l

theorem moving_limit (h : matching ν B) (g : Growth l N P) (lim : Tendsto A l (𝓝 a))
    (ap : 0 < a) (au : a < 1) (ep : 0 < ε) :
    Tendsto (fun i : Moving ν B N P A c ε =>
      (P i.idx:ℝ)*(sphereMass (N i.idx) i.t-q i.t i.w)/scale N P i.idx)
      (moving l ν B N P A c ε) (𝓝 (correction ν a)) := by
  let I := Moving ν B N P A c ε
  let j := moving l ν B N P A c ε
  let f : I → ι := Moving.idx
  let w := fun i : I => i.w
  have ft : Tendsto f j l := tendsto_comap
  have nt := g.nt.comp ft
  have sm := g.small.comp ft
  have nb := ft.eventually g.le
  have obs : Tendsto (fun i : I => observedCDF (N i.idx) (P i.idx) i.t) j (𝓝 a) := by
    have z := (((lim.comp ft).mul_const c).abs.add_const (2*ε)).mul sm
    rw [mul_zero] at z
    apply near_limit (lim.comp ft) z
    filter_upwards [ft.eventually g.basic] with i b
    have s : 0 ≤ scale N P i.idx := b.2.2.2.2.2.le
    change |observedCDF (N i.idx) (P i.idx) i.t - A i.idx| ≤
      (|A i.idx*c|+2*ε)*scale N P i.idx
    have k := i.rank
    dsimp only at k
    rcases k with d|d <;> rw [d] <;> apply abs_le.mpr <;> constructor <;>
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self (A i.idx*c)) s,
        mul_le_mul_of_nonneg_right (neg_le_abs (A i.idx*c)) s,mul_nonneg ep.le s]
  have good : ∀ᶠ i in j, w i ∉ exceptional ν B (N (f i)) := Eventually.of_forall fun i => i.good
  have bd : ∀ᶠ i in j, ∀ k, |w i k| ≤ B := by
    filter_upwards [good] with i k
    exact not_not.mp (fun bad => k (Or.inl bad))
  obtain ⟨ok,reg⟩ := rank_regime (N:=N ∘ f) (P:=P ∘ f) (t:=Moving.t) nt nb sm ap au obs
  exact relative_tail reg ok bd (good_moments nt (g.sep.comp ft) h reg good)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Mean -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {A : ι → ℝ} {a c ε : ℝ}

theorem moving_mean (h : matching ν B) (g : Growth l N P) (lim : Tendsto A l (𝓝 a))
    (ap : 0 < a) (au : a < 1) (ep : 0 < ε) :
    ∀ᶠ i in l, let s := scale N P i
              let k := A i*correction ν a*s
              ∀ t, observedCDF (N i) (P i) t = A i+k-2*(ε*s) ∨
                observedCDF (N i) (P i) t = A i+k+2*(ε*s) →
                |observedCDF (N i) (P i) t-columnMean ν (N i) (P i) t-k| ≤ ε*s := by
  let c := correction ν a
  let δ := min (ε/4) 1
  have dp : 0 < δ := by unfold δ;positivity
  have du : δ ≤ 1 := min_le_right ..
  have ds : 4*δ ≤ ε := by linarith only [show δ ≤ ε/4 from min_le_left ..]
  have pass := (Metric.tendsto_nhds.mp (moving_limit (c:=c) h g lim ap au ep)) δ dp
  rw [moving,eventually_comap] at pass
  have con : Continuous (fun x : ℝ => rankCost x c ε) := by unfold rankCost;fun_prop
  have cost := ((con.tendsto a).comp lim).mul g.small
  have small := (lim.mul_const c).abs.mul g.small
  rw [mul_zero] at cost small
  filter_upwards [g.basic,pass,g.nt.eventually (exceptional_size h dp),
    cost.eventually (gt_mem_nhds dp),small.eventually (gt_mem_nhds zero_lt_one)] with i b all bad z y
  have np := b.2.1
  have le := b.2.2.1
  have pp := np.trans_le le
  letI : NeZero (P i) := ⟨by exact_mod_cast pp.ne'⟩
  have sp := b.2.2.2.2.2
  have ps := (one_div_le_one_div_of_le np le).trans b.2.2.2.2.1
  dsimp only
  intro t rank
  refine average_shift (P i) rank ep sp dp du ds ps y.le z.le
    (exceptional_meas ν B (N i)) (bad.trans (mul_le_mul_of_nonneg_left b.2.2.2.2.1 dp.le)) ?_
  intro w ok
  let j : Moving ν B N P A c ε := ⟨i,t,w,ok,rank⟩
  have v := all j rfl
  rw [Real.dist_eq] at v
  change |(P i:ℝ)*(sphereMass (N i) t-q t w)/scale N P i-c| < δ at v
  rw [div_sub' sp.ne',mul_comm (scale N P i) c,abs_div,abs_of_pos sp,div_lt_iff₀ sp] at v
  exact v.le

end SelfNormalized.WildCube.Cone
end
end

/-! ## Sequence -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ} {X : ι → ℝ} {J : ℝ}

variable {A : ι → ℝ} {a c ε : ℝ}

/-- Signed coverage error with a total convention for the unused case p = 0. -/
def gaussError (ν : ProbabilityMeasure ℝ) (n p : ℕ) (a : ℝ) : ℝ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    signedError ν n (gaussianRows p) a

theorem gaussError_eq [NeZero p] (a : ℝ) :
    gaussError ν n p a = signedError ν n (gaussianRows p) a := by
  rw [gaussError,dif_neg (NeZero.ne p)]

theorem moving_signed (h : matching ν B) (g : Growth l N P) (lim : Tendsto A l (𝓝 a))
    (hp : 0 < η) (ha : a ∈ Icc η (1-η)) (hc : ∀ᶠ i in l, A i ∈ Icc η (1-η)) :
    Tendsto (fun i => gaussError ν (N i) (P i) (A i)/scale N P i) l (𝓝 (a*correction ν a)) := by
  let c := correction ν a
  have ap := hp.trans_le ha.1
  have au : a < 1 := by linarith [ha.2]
  suffices Tendsto (fun i => gaussError ν (N i) (P i) (A i)/scale N P i - A i*c) l (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using this.add (lim.mul_const c)
  rw [Metric.tendsto_nhds]
  intro δ dp
  let C := 2+2*scaleFactor 1 B (η/4)
  have cp : 0 < C := by unfold C scaleFactor;positivity
  let ε := (δ/2)/C
  have eps : 0 < ε := by unfold ε;positivity
  have cd : C*ε < δ := by unfold ε;rw [mul_div_cancel₀ _ cp.ne'];linarith
  have near := (((lim.mul_const c).mul g.small).abs).add (g.small.const_mul (2*ε))
  rw [mul_zero,abs_zero,mul_zero,add_zero] at near
  filter_upwards [hc,g.basic,moving_mean h g lim ap au eps,g.tiny eps B,g.floor hp,
    near.eventually (gt_mem_nhds (half_pos hp))] with i hi b rank tiny fl z
  have pp := b.2.1.trans_le b.2.2.1
  letI : NeZero (P i) := ⟨by exact_mod_cast pp.ne'⟩
  let s := scale N P i
  have sp : 0 < s := b.2.2.2.2.2
  have cen : |A i*c*s|+2*(ε*s) ≤ η/2 := by rw [←mul_assoc 2]; exact z.le
  have v := displacement (p:=P i) b.1 h hp hi (mul_pos eps sp) cen fl tiny rank
  rw [Real.dist_eq,sub_zero,gaussError_eq]
  change |signedError ν (N i) (gaussianRows (P i)) (A i) / s - A i*c| < δ
  rw [div_sub' sp.ne',mul_comm s (A i*c),abs_div,abs_of_pos sp,div_lt_iff₀ sp]
  exact v.trans_lt (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right cd sp)

def normalizedDiff (ν : ProbabilityMeasure ℝ) (n p : ℕ) (a : ℝ) : ℝ :=
  gaussError ν n p a/sharpScale n p - a * correction ν a

theorem moving_zero (h : matching ν B) (g : Growth l N P) (lim : Tendsto A l (𝓝 a))
    (hp : 0 < η) (ha : a ∈ Icc η (1-η)) (hc : ∀ᶠ i in l, A i ∈ Icc η (1-η)) :
    Tendsto (fun i => normalizedDiff ν (N i) (P i) (A i)) l (𝓝 0) := by
  have ap := hp.trans_le ha.1
  have c : ContinuousAt (fun x => x*correction ν x) a := by
    unfold correction
    fun_prop (disch:=positivity)
  have z := (moving_signed h g lim hp ha hc).sub (c.tendsto.comp lim)
  rw [sub_self] at z
  exact z

end SelfNormalized.WildCube.Cone
end
end

/-! ## Uniform -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

/-- A uniform signed expansion, including both endpoints of the level interval.
The same threshold k applies to every eligible sample size, dimension and level. -/
theorem uniform_expansion (h : matching ν B) (hp : 0 < η) {ε : ℝ} (ep : 0 < ε) :
    ∃ k : ℕ, ∀ n p : ℕ, k+2 ≤ n → n ≤ p →
      log n/log p ≤ 1/((k:ℝ)+1) → sharpScale n p ≤ 1/((k:ℝ)+1) →
      ∀ a ∈ Icc η (1-η), |normalizedDiff ν n p a| ≤ ε := by
  by_contra! bad
  choose N P r using bad
  choose A ha err using fun k => (r k).2.2.2.2
  obtain ⟨a,ha0,φ,mono,lim⟩ := isCompact_Icc.tendsto_subseq ha
  have ft := mono.tendsto_atTop
  have nt : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ N k by have := (r k).1;omega) tendsto_id
  have z : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have rt : Tendsto (fun k => log (N k)/size P k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => (r k).2.2.1) z
    have np : 1 ≤ N k := by have := (r k).1;omega
    have pp := np.trans (r k).2.1
    exact div_nonneg (log_nonneg (by exact_mod_cast np)) (log_nonneg (by exact_mod_cast pp))
  have st : Tendsto (scale N P) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => (r k).2.2.2.1) z
    unfold scale sharpScale
    positivity
  have g : Growth atTop (N ∘ φ) (P ∘ φ) :=
    ⟨nt.comp ft,Eventually.of_forall fun k => Nat.cast_le.mpr (r (φ k)).2.1,
       rt.comp ft,st.comp ft⟩
  have cv := moving_zero h g lim hp ha0 (Eventually.of_forall fun k => ha (φ k))
  obtain ⟨k,b⟩ := ((Metric.tendsto_nhds.mp cv) ε ep).exists
  rw [Real.dist_eq,sub_zero] at b
  exact not_le_of_gt (err (φ k)) b.le

end SelfNormalized.WildCube.Cone
end
end

/-! ## Bias -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem large_power {k : ℕ} (hn : k+2 ≤ n) (grow : n^(k+1) ≤ p) :
    n ≤ p ∧ 0 < sharpScale n p ∧ log n/log p ≤ 1/((k:ℝ)+1) := by
  have nn : 1 < n := by omega
  have np : 1 < (n:ℝ) := by exact_mod_cast nn
  have le : n ≤ p := (Nat.le_self_pow (by omega : k+1 ≠ 0) n).trans grow
  have pp : 1 < (p:ℝ) := by exact_mod_cast nn.trans_le le
  have lp := log_pos pp
  have nz := zero_lt_one.trans np
  have l := log_le_log (pow_pos nz (k+1)) (show (n:ℝ)^(k+1) ≤ (p:ℝ) by exact_mod_cast grow)
  rw [log_pow,Nat.cast_add,Nat.cast_one] at l
  refine ⟨le,by unfold sharpScale;positivity,?_⟩
  rw [div_le_div_iff₀ lp (by positivity),one_mul,mul_comm]
  exact l

theorem coeff_bounds (h : matching ν B) (hp : 0 < η) {a : ℝ} (ha : a ∈ Icc η (1-η)) :
    1-fourthWeight ν ≤ a*correction ν a ∧ a*correction ν a ≤ -η^2 := by
  have ap := hp.trans_le ha.1
  have lo : η ≤ log (1/a) := by
    rw [one_div,log_inv]
    linarith only [log_le_sub_one_of_pos ap,ha.2]
  have bot : η^2 ≤ a*log (1/a) := by
    rw [sq]
    exact mul_le_mul ha.1 lo hp.le ap.le
  have top : a*log (1/a) ≤ 1 := by
    have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (one_div_pos.mpr ap)) ap.le
    rw [mul_sub,mul_one_div,mul_one,div_self ap.ne'] at k
    linarith
  unfold correction
  have w : 1-fourthWeight ν ≤ -1 := by linarith only [fourth_lower h]
  constructor
  · linarith only [mul_le_mul_of_nonpos_left top (show 1-fourthWeight ν ≤ 0 by linarith)]
  linarith only [bot,mul_le_mul_of_nonneg_right w ((sq_nonneg η).trans bot)]

/-- Signed two-sided estimates for the actual coverage error. In particular,
the upper estimate is negative uniformly on the compact level interval. -/
theorem sharp_window (h : matching ν B) (hp : 0 < η) (hu : η < 1/2) :
    ∃ k : ℕ, ∀ n p : ℕ, ∀ [NeZero p], k+2 ≤ n → n^(k+1) ≤ p →
      sharpScale n p ≤ 1/((k:ℝ)+1) → ∀ a ∈ Icc η (1-η),
      -(fourthWeight ν)*sharpScale n p ≤ signedError ν n (gaussianRows p) a ∧
      signedError ν n (gaussianRows p) a ≤ -(η^2/2)*sharpScale n p := by
  obtain ⟨k,z⟩ := uniform_expansion h hp (by positivity : 0 < η^2/2)
  refine ⟨k,?_⟩
  intro n p pp hn le sm a ha
  obtain ⟨np,sp,rat⟩ := large_power hn le
  have b := z n p hn np rat sm a ha
  rw [normalizedDiff,gaussError_eq] at b
  obtain ⟨x,y⟩ := abs_le.mp b
  obtain ⟨lo,hi⟩ := coeff_bounds h hp ha
  rw [←le_div_iff₀ sp,←div_le_iff₀ sp]
  constructor
  · nlinarith only [x,lo,hu,hp]
  linarith only [hi,y]

end SelfNormalized.WildCube.Cone
end
end

/-! ## Rate -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem lower_band (n p : ℕ) [NeZero n] [NeZero p] :
    1/(n:ℝ) ≤ bandRemainder n p ∧ sharpScale n p ≤ bandRemainder n p := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have b : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have r : (1:ℝ) ≤ bandLog n p ∧ log p ≤ bandLog n p := by
    have u := log_nonneg a
    have v := log_nonneg b
    unfold bandLog
    rw [log_mul (by positivity) (by positivity)]
    constructor <;> linarith
  exact ⟨div_le_div_of_nonneg_right (one_le_pow₀ r.1) (by positivity),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (log_nonneg b) r.2 2) (by positivity)⟩

/-- The manuscript's quadratic log rate for Gaussian data. There is no
upper dimension cutoff in this finite-sample bound. -/
theorem uniform_rate (h : matching ν B) (hp : 0 < η) (hu : η < 1/2) :
    ∃ (K : ℕ) (C : ℝ), 1 ≤ K ∧ 0 < C ∧
      ∀ n p : ℕ, ∀ [NeZero n] [NeZero p], n^K ≤ p →
      uniformError (gaussianRows p) (wildSingle (n:=n) ν .absolute) η ≤ C * bandRemainder n p := by
  obtain ⟨k,win⟩ := sharp_window h hp hu
  let C := (k:ℝ)+2+fourthWeight ν
  have m := fourth_lower h
  have cp : 0 < C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine ⟨k+1,C,by omega,cp,?_⟩
  intro n p nn pp grow
  apply (uniform_iff hp hu (gaussianRows p)).mpr
  intro a ha
  have unit : |signedError ν n (gaussianRows p) a| ≤ 1 := by
    let A := {x : Rows n p | wildSingle ν .absolute x a}
    change |(sample (gaussianRows p) n).real A - a| ≤ 1
    have lo : 0 ≤ (sample (gaussianRows p) n).real A := measureReal_nonneg
    letI : IsProbabilityMeasure (sample (gaussianRows p) n) := Measure.pi.instIsProbabilityMeasure _
    have hi : (sample (gaussianRows p) n).real A ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
  obtain ⟨low,b⟩ := lower_band n p
  by_cases hn : k+2 ≤ n
  · by_cases sm : sharpScale n p ≤ 1/((k:ℝ)+1)
    · obtain ⟨x,y⟩ := win n p hn grow sm a ha
      have sp := (large_power hn grow).2.1
      have d : fourthWeight ν*sharpScale n p ≤ C*bandRemainder n p :=
        mul_le_mul (by unfold C;linarith [Nat.cast_nonneg (α:=ℝ) k]) b sp.le cp.le
      rw [abs_of_nonpos (y.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) sp.le))]
      linarith only [x,d]
    · have k1 : (k:ℝ)+1 ≤ C := by unfold C;linarith
      have d := (one_div_le_one_div_of_le (by positivity) k1).trans ((le_of_not_ge sm).trans b)
      exact unit.trans (by rw [mul_comm];exact (div_le_iff₀ cp).mp d)
  have nz : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d : (n:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast le_of_not_ge hn
  have y := (one_div_le_one_div_of_le nz (show (n:ℝ) ≤ C by unfold C;linarith)).trans low
  exact unit.trans (by rw [mul_comm];exact (div_le_iff₀ cp).mp y)

end SelfNormalized.WildCube.Cone
end
end

/-! ## Example -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

open FractionalClass RareMoments RareColumns
theorem normal_eq : stdScalar 0 0 = normalRef := by
  letI := markLaw_probability (le_refl (0:ℝ)) zero_le_one
  rw [←(std_push 0 0).map_eq]
  have coord : latentScalar 0 0 = Prod.snd := by
    funext z
    simp [latentScalar,entry,PolynomialJoint.shift,sigma]
  rw [coord,RareMoments.law,Measure.map_snd_prod,measure_univ,one_smul]

theorem normal_rows (p : ℕ) :
    gaussianRows p = stdRow p 0 0 le_rfl zero_le_one := by
  apply Subtype.ext
  change iidNormal p = Measure.pi (fun _ : Fin p => stdScalar 0 0)
  rw [normal_eq]

/-- The sharpness example belongs to the stated class for every projection
size. These constants do not vary with either dimension or sample size. -/
theorem normal_data (S : ℝ) (n p : ℕ) :
    Data S 3 1 1 1 (exp (-(1/48:ℝ))) n (gaussianRows p) := by
  rw [normal_rows]
  refine ⟨standardized_row le_rfl zero_le_one,?_,identity_spectral le_rfl zero_le_one,?_⟩
  · intro j
    have m := row_fractional (p:=p) (A:=0) (le_refl (0:ℝ)) zero_le_one
      (by norm_num : (0:ℝ) < 4) le_rfl j
    refine ⟨m.1,?_⟩
    have e := FractionalClass.evaluate (A:=0) (le_refl (0:ℝ)) zero_le_one j
    have eq := integral_map (μ:=((stdRow p 0 0 le_rfl zero_le_one):Measure _))
      e.measurable.aemeasurable (show Measurable (fun x : ℝ => x^4) by fun_prop).aestronglyMeasurable
    rw [e.map_eq,normal_eq,normal_moment_24.2] at eq
    have f (x : ℝ) : |x|^(4:ℝ) = x^4 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Even.pow_abs (by decide : Even 4)]
    simp_rw [f]
    exact eq.symm.le
  intro J ne _ u v b
  exact projected_gap (p:=p) (A:=0) (le_refl (0:ℝ)) (by norm_num) (by norm_num)
    J ne (by simpa using Finset.card_le_univ J) u v b

end SelfNormalized.WildCube.Cone
end
end

/-! ## Window -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {γ β : ℝ}
theorem dimension_admissible (gp : 0 < γ) (gb : γ < β) :
    ∀ᶠ n : ℕ in atTop, (gaussianDimension γ n:ℝ) ≤ exp ((n:ℝ)^β) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (sub_pos.mpr gb)).comp ht
  filter_upwards [grow.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n d hn
  have pp : 0 < (gaussianDimension γ n:ℝ) := by exact_mod_cast gaussianDimension_pos γ n
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [←log_le_log_iff pp (exp_pos _),log_exp]
  apply (log_window gp n hn).2.trans
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ)^(β-γ) from d) (by positivity :
    0 ≤ (n:ℝ)^γ)).trans_eq
  rw [←Real.rpow_add np,sub_add_cancel]

theorem dimension_above (gp : 0 < γ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, n^k ≤ gaussianDimension γ n := by
  filter_upwards [large_log gp k,eventually_ge_atTop 1] with n h hn
  have pp : 0 < (gaussianDimension γ n:ℝ) := by exact_mod_cast gaussianDimension_pos γ n
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have w : (n:ℝ)^k ≤ (gaussianDimension γ n:ℝ) := by
    rw [←log_le_log_iff (pow_pos np k) pp,log_pow]
    exact h
  exact_mod_cast w

theorem band_compare (np : 0 < (n:ℝ)) (le : n ≤ p) (lp : 1 ≤ log p) :
    bandRemainder n p ≤ 9*sharpScale n p := by
  have pp := np.trans_le (Nat.cast_le.mpr le)
  have ln := log_le_log np (Nat.cast_le (α:=ℝ) |>.mpr le)
  have h : bandLog n p ≤ 3*log p := by
    rw [bandLog,log_mul np.ne' pp.ne']
    linarith
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 0 < n by exact_mod_cast np)
  have lo : 0 ≤ bandLog n p := by
    rw [bandLog,log_mul np.ne' pp.ne']
    linarith [log_nonneg nn]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ lo h 2) np.le).trans_eq
  unfold sharpScale
  ring

end SelfNormalized.WildCube.Cone
end
end

/-! ## Optimal -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

variable {γ β : ℝ}
/-- The example lies in the allowed model class, including the rounded dimension
restriction, and its signed error has at least the displayed size at every
central level. The lower bound is expressed on the exact manuscript scale. -/
theorem admissible_sharp (h : matching ν B) (hp : 0 < η) (hu : η < 1/2)
    (gp : 0 < γ) (gb : γ < β) (bu : β ≤ 1/2) (S : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let p := gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      (p:ℝ) ≤ exp ((n:ℝ)^β) ∧ Data S 3 1 1 1 (exp (-(1/48:ℝ))) n (gaussianRows p) ∧
      ∀ a ∈ Icc η (1-η), signedError ν n (gaussianRows p) a ≤
        -(η^2/18)*bandRemainder n p := by
  obtain ⟨k,W⟩ := sharp_window h hp hu
  filter_upwards [dimension_admissible gp gb,dimension_above gp (k+1),
    small_scale gp (gb.trans_le bu) (show 0 < 1/((k:ℝ)+1) by positivity),
    eventually_ge_atTop (k+2)] with n adm gr sm hn
  let p := gaussianDimension γ n
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have d := band_compare np (large_power hn gr).1 (log_window gp n (by omega)).1
  refine ⟨adm,normal_data S n p,?_⟩
  intro a ha
  apply (W n p hn gr sm a ha).2.trans
  linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg η)]

/-- Every uniform rate for this class must dominate D²/n along each
permitted exponential sequence. This is a necessary condition on a proposed
upper bound and does not assume that any specific rate works. -/
theorem rate_floor (h : matching ν B) (hp : 0 < η) (hu : η < 1/2)
    (gp : 0 < γ) (gb : γ < β) (bu : β ≤ 1/2) {rate : ℕ → ℕ → ℝ}
    (upper : Upper rate ν η β 3 1 1 1 (exp (-(1/48:ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * bandRemainder n (gaussianDimension γ n) ≤ rate n (gaussianDimension γ n) := by
  obtain ⟨C,S,cp,_,u⟩ := upper
  refine ⟨(η^2/18)/C,by positivity,?_⟩
  filter_upwards [admissible_sharp h hp hu gp gb bu S,eventually_ge_atTop 1] with n d hn
  let p := gaussianDimension γ n
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  letI : NeZero n := ⟨by omega⟩
  have a : η ∈ Icc η (1-η) := ⟨le_rfl,by linarith⟩
  have y := (uniform_iff hp hu (gaussianRows p)).mp
    (u n p d.1 (gaussianRows p) d.2.1) η a
  rw [div_mul_eq_mul_div,div_le_iff₀ cp]
  have x : signedError ν n (gaussianRows p) η ≤ -(η^2/18)*bandRemainder n p := d.2.2 η a
  change η^2/18*bandRemainder n p ≤ rate n p*C
  linarith only [x,(abs_le.mp y).1]

end SelfNormalized.WildCube.Cone
end
end

/-! ## Scope -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Cone
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η : ℝ}

theorem no_smaller_rate (h : matching ν B) (hp : 0 < η) (hu : η < 1/2)
    {γ β : ℝ} (gp : 0 < γ) (gb : γ < β) (bu : β ≤ 1/2) {rate : ℕ → ℕ → ℝ}
    (tiny : Tendsto (fun n : ℕ => rate n (gaussianDimension γ n) /
      bandRemainder n (gaussianDimension γ n)) atTop (𝓝 0)) :
    ¬ Upper rate ν η β 3 1 1 1 (exp (-(1/48:ℝ))) := by
  intro u
  obtain ⟨c,cp,lo⟩ := rate_floor h hp hu gp gb bu u
  obtain ⟨n,h1,h2,hn⟩ := (lo.and ((tiny.eventually (gt_mem_nhds cp)).and
    (eventually_ge_atTop 1))).exists
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (gaussianDimension γ n) := ⟨(gaussianDimension_pos γ n).ne'⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pos := (one_div_pos.mpr np).trans_le (lower_band n (gaussianDimension γ n)).1
  exact not_le_of_gt ((div_lt_iff₀ pos).mp h2) h1

/-- The general iid statement at the currently verified rate, with its
Gaussian sharpness component on the original, finer scale. -/
theorem single_cube_root {β M κ K b ρ : ℝ} (par : Parameters ν B η β M κ K b ρ) :
    Upper Replica.cubeRate ν η β M κ K b ρ ∧ GaussianLimit ν η β := by
  obtain ⟨C,S,cp,sp,e⟩ := Replica.coverage_all par
  refine ⟨⟨C,S,cp,sp,?_⟩,theorem_4_3_single_gaussian par⟩
  intro n p _ _ _ P d
  exact e n p P d

/-- With the sharpness conjunct proved, the full single assertion is equivalent
to the general upper bound alone. This equivalence supplies neither direction
of a rate comparison between the latter bound and the cube-root bound. -/
theorem single_iff_upper :
    Theorem43Single ↔ ∀ (ν : ProbabilityMeasure ℝ) (B η β M κ K b ρ : ℝ),
      Parameters ν B η β M κ K b ρ → Upper bandRemainder ν η β M κ K b ρ := by
  constructor
  · intro full v d e f g i j k m par
    exact (full v d e f g i j k m par).1
  intro upper v d e f g i j k m par
  exact ⟨upper v d e f g i j k m par,theorem_4_3_single_gaussian par⟩

end SelfNormalized.WildCube.Cone
end
end
