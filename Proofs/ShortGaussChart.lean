import ShortGaussEnvelope
/-! The multivariate short-row Gaussian probability in density coordinates. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff

open Curve (Datum Z normalizer_uniform modelDatum)
open GaussianOrthant (bil)
variable {p r : ℕ} {κ K : ℝ}

def residual (u : E r p) := 1 - ∑ i, (u i).1 ^ 2
def shift (u : E r p) (j : Fin p) := (∑ i, (u i).2 j) / √(residual u)
def squares (u : E r p) (j : Fin p) := (∑ i, (u i).2 j ^ 2) / residual u
def scale (u : E r p) (j : Fin p) := √(1 + squares u j)
def arg (u : E r p) (y : Vec p) (j : Fin p) := scale u j * y j - shift u j
def pre (d : Datum p κ K) (u : E r p) (_ : Vec p) := (∏ j, scale u j) * (Z d)⁻¹
def exponent (d : Datum p κ K) (u : E r p) (y : Vec p) :=
  -(bil d.H (arg u y) (arg u y))/2

abbrev Good (f : Kernel (Datum p κ K) (E r p) p) := Controlled U f

theorem time_good (i : Fin r) :
    Good (p:=p) (κ:=κ) (K:=K) (fun _ t _ => (t i).1) := by
  let L : E r p →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Vec p)).comp (ContinuousLinearMap.proj i)
  apply Controlled.linear L
  refine ⟨1,?_⟩
  intro t ht
  have le : (t i).1 ^ 2 ≤ ∑ j, (t j).1 ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (t j).1) (Finset.mem_univ i)
  change |(t i).1| ≤ 1
  apply abs_le_of_sq_le_sq _ zero_le_one
  linarith [ht.1]

theorem row_good (i : Fin r) (j : Fin p) :
    Good (κ:=κ) (K:=K) (fun _ t _ => (t i).2 j) := by
  let L : E r p →L[ℝ] Vec p := (ContinuousLinearMap.snd ℝ ℝ (Vec p)).comp (ContinuousLinearMap.proj i)
  let Q : Vec p →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact Controlled.linear (Q.comp L) ⟨2, fun t ht => (ht.2 i j).le⟩

theorem res_good : Good (p:=p) (κ:=κ) (K:=K) (r:=r) (fun _ t _ => residual t) :=
  (Controlled.scalar 1).sub (Controlled.sum Finset.univ (fun i _ (t : E r p) _ => (t i).1 ^ 2)
    (fun i => (time_good i).sq))

theorem res_lower (t : E r p) (ht : t ∈ U) : 1/4 ≤ residual t := ht.1.le

theorem shift_good (j : Fin p) :
    Good (r:=r) (κ:=κ) (K:=K) (fun _ t _ => shift t j) := by
  have num : Good (r:=r) (κ:=κ) (K:=K) (fun _ t _ => ∑ i, (t i).2 j) :=
    Controlled.sum Finset.univ (fun i _ (t : E r p) _ => (t i).2 j) (fun i => row_good i j)
  have den := (res_good (p:=p) (r:=r) (κ:=κ) (K:=K)).sqrt
    ⟨1/4,by norm_num,fun _ t ht _ => res_lower t ht⟩
  simpa only [shift,div_eq_mul_inv] using
    num.mul (den.inv ⟨√(1/4),by positivity,fun _ t ht _ => sqrt_le_sqrt (res_lower t ht)⟩)

theorem squares_pos (u : E r p) (hu : u ∈ U) (j : Fin p) : 0 ≤ squares u j :=
  div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) ((by norm_num : (0:ℝ) ≤ 1/4).trans (res_lower u hu))

theorem squares_good (j : Fin p) :
    Good (r:=r) (κ:=κ) (K:=K) (fun _ t _ => squares t j) := by
  have num : Good (r:=r) (κ:=κ) (K:=K) (fun _ t _ => ∑ i, (t i).2 j ^ 2) :=
    Controlled.sum Finset.univ (fun i _ (t : E r p) _ => (t i).2 j ^ 2) (fun i => (row_good i j).sq)
  simpa only [squares,div_eq_mul_inv] using
    num.mul (res_good.inv ⟨1/4,by norm_num,fun _ t ht _ => res_lower t ht⟩)

theorem scale_good (j : Fin p) :
    Good (r:=r) (κ:=κ) (K:=K) (fun _ t _ => scale t j) :=
  ((Controlled.scalar 1).add (squares_good j)).sqrt
    ⟨1,zero_lt_one,fun _ t ht _ => le_add_of_nonneg_right (squares_pos t ht j)⟩

theorem arg_good (j : Fin p) :
    Good (r:=r) (κ:=κ) (K:=K) (fun _ t y => arg t y j) :=
  ((scale_good j).mul (Controlled.spatial j)).sub (shift_good j)

theorem pre_good (kp : 0 < κ) (Kp : 0 < K) : Good (p:=p) (κ:=κ) (K:=K) (r:=r) pre :=
  (Controlled.prod Finset.univ (fun j _ t _ => scale t j) scale_good).mul
    (Controlled.constant (fun i => (Z i)⁻¹) (normalizer_uniform p kp Kp))

theorem exponent_good : Good (p:=p) (κ:=κ) (K:=K) (r:=r) exponent := by
  have b : Good (p:=p) (κ:=κ) (K:=K) (r:=r)
      (fun i t y => bil i.H (arg t y) (arg t y)) := by
    unfold bil
    apply Controlled.sum Finset.univ (fun j (i : Datum p κ K) (t : E r p) y =>
      ∑ k, arg t y j * (i.H j k * arg t y k))
    intro j
    apply Controlled.sum Finset.univ (fun k (i : Datum p κ K) (t : E r p) y =>
      arg t y j * (i.H j k * arg t y k))
    intro k
    exact (arg_good j).mul ((Controlled.constant (fun i : Datum p κ K => i.H j k)
      ⟨κ⁻¹, fun i => i.entries j k⟩).mul (arg_good k))
  unfold exponent
  simp only [div_eq_mul_inv]
  exact b.neg.mul (Controlled.scalar _)

end SelfNormalized.FixedEndpoint.Short
