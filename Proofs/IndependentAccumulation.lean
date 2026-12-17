import TwoTermProducts
noncomputable section
namespace SelfNormalized.IndependentExpansion
open RectangleProduct MeasureTheory ProbabilityTheory Real Finset Set TwoTermProducts Specification Experiments
open scoped BigOperators

variable {ι : Type*}
private theorem total_abs_nonneg (f : ι → ℝ) (J : List ι) :
    0 ≤ total (fun j => |f j|) J := by
  induction J with
  | nil => simp [total]
  | cons j J ih => exact add_nonneg (abs_nonneg _) ih

private theorem product_le_exp {g s : ι → ℝ} {a : ℝ}
    (h : ∀ j, |g j| ≤ exp (-(a * s j))) (J : List ι) :
    |product g J| ≤ exp (-(a * total s J)) := by
  induction J with
  | nil => simp [product, total]
  | cons j J ih =>
    change |g j * product g J| ≤ exp (-(a * (s j + total s J)))
    rw [abs_mul]
    calc
      _ ≤ exp (-(a * s j)) * exp (-(a * total s J)) :=
        mul_le_mul (h j) ih (abs_nonneg _) (le_of_lt (exp_pos _))
      _ = _ := by rw [← exp_add]; congr 1; ring

private theorem linear_le_exp {g s : ι → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hs : ∀ j, s j ≤ 1)
    (hg : ∀ j, |g j| ≤ exp (-(a * s j))) (d : ι → ℝ) (J : List ι) :
    |linear g d J| ≤ exp (a * (1 - total s J)) * total (fun j => |d j|) J := by
  induction J with
  | nil => simp [linear, total]
  | cons j J ih =>
    let S := total s J
    let L := total (fun z => |d z|) J
    let w := exp (a * (1 - (s j + S)))
    have h₁ : exp (-(a * s j)) * exp (a * (1-S)) = w := by
      dsimp [w]; rw [← exp_add]; congr 1; ring
    have h₂ : exp (-(a*S)) ≤ w := by
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr (hs j))]
    change |g j * linear g d J + d j * product g J| ≤ w * (|d j| + L)
    calc
      _ ≤ |g j * linear g d J| + |d j * product g J| := abs_add_le ..
      _ = |g j| * |linear g d J| + |d j| * |product g J| := by rw [abs_mul, abs_mul]
      _ ≤ exp (-(a*s j)) * (exp (a*(1-S)) * L) + |d j| * w := by
        apply add_le_add
        · exact mul_le_mul (hg j) ih (abs_nonneg _) (le_of_lt (exp_pos _))
        · exact mul_le_mul_of_nonneg_left ((product_le_exp hg J).trans h₂) (abs_nonneg _)
      _ = _ := by rw [←mul_assoc,h₁]; ring

private theorem perturbation_remainder {g d s : ι → ℝ} (hs : ∀ j, s j ≤ 1)
    (hg : ∀ j, |g j| ≤ exp (-((1/2:ℝ) * s j)))
    (hd : ∀ j, |g j + d j| ≤ exp (-((1/2:ℝ) * s j))) (J : List ι) :
    |product (fun j => g j + d j) J - product g J - linear g d J| ≤
      exp (1 - total s J / 2) * (total (fun j => |d j|) J)^2 / 2 := by
  induction J with
  | nil => simp [product,total,linear]
  | cons j J ih =>
    let S := total s J
    let L := total (fun z => |d z|) J
    let w := exp (1-(s j+S)/2)
    let err := product (fun j => g j + d j) J - product g J - linear g d J
    have hw : 0 ≤ w := le_of_lt (exp_pos _)
    have hL : 0 ≤ L := total_abs_nonneg _ J
    have h₁ : exp (-((1/2:ℝ)*s j)) * exp (1-S/2) = w := by
      dsimp [w]; rw [←exp_add]; congr 1; ring
    have h₂ : exp ((1/2:ℝ)*(1-S)) ≤ w := by
      apply exp_le_exp.mpr
      linarith [hs j]
    have ht : |linear g d J| ≤ w * L :=
      (linear_le_exp (a:=(1/2:ℝ)) (by norm_num) hs hg d J).trans
        (mul_le_mul_of_nonneg_right h₂ hL)
    have ident : product (fun j => g j + d j) (j::J) - product g (j::J) -
            linear g d (j::J) = (g j+d j)*err + d j * linear g d J := by
      change (g j+d j)*product _ J - g j * product g J -
       (g j * linear g d J + d j * product g J) = _
      dsimp [err]; ring
    rw [ident]
    change |(g j+d j)*err + d j*linear g d J| ≤ w*(|d j|+L)^2/2
    calc
      _ ≤ |(g j + d j)*err| + |d j*linear g d J| := abs_add_le ..
      _ = |g j + d j| * |err| + |d j| * |linear g d J| := by rw [abs_mul,abs_mul]
      _ ≤ exp (-((1/2:ℝ)*s j)) * (exp (1-S/2) * L^2/2) + |d j| * (w*L) := by
        exact add_le_add (mul_le_mul (hd j) ih (abs_nonneg _) (le_of_lt (exp_pos _)))
          (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
      _ = w*L^2/2 + |d j| *(w*L) := by rw [←h₁]; ring
      _ ≤ _ := by nlinarith [mul_nonneg hw (sq_nonneg |d j|)]

private theorem linear_difference (g d c : ι → ℝ) (J : List ι) :
    linear g d J - linear g c J = linear g (fun j => d j-c j) J := by
  induction J with
  | nil => simp [linear]
  | cons j J ih => simp only [linear]; rw [← ih]; ring

private theorem lprod {p}(f:Fin p→ℝ):product f (List.ofFn id)=∏j,f j:=by
  simp [product,List.map_ofFn,Fin.prod_ofFn]
private theorem lsum {p}(f:Fin p→ℝ):total f (List.ofFn id)=∑j,f j:=by
  simp [total,List.map_ofFn,Fin.sum_ofFn]

/-- An absolute floor of a/p or b/p in each scalar approximation preserves the
second-order product cancellation. Both the measures and the signed scalar
coefficients may differ with the coordinate. -/
theorem weightedProduct {p:ℕ}(hp:0<p)(f g c:Fin p→ℝ){a b:ℝ}(a0:0≤a)(a1:a≤1/2)(b0:0≤b)
    (fu:∀j,0≤f j)(gu:∀j,g j∈Set.Icc 0 1)
    (ea:∀j,|f j-g j|≤a*(1-g j+(p:ℝ)⁻¹))
    (eb:∀j,|f j-g j-c j|≤b*(1-g j+(p:ℝ)⁻¹)):
    |(∏j,f j)-(∏j,g j)-linear g c (List.ofFn id)| ≤
      16*exp 2*(b+a^2):=by
  let e:=fun j=>f j-g j
  let s:=fun j=>1-g j
  let t:=fun j=>s j-2*a/(p:ℝ)
  let J:List (Fin p):=List.ofFn id
  let S:=∑j,s j
  have hp0:0<(p:ℝ):=by exact_mod_cast hp
  have s0 (j):0≤s j:=sub_nonneg.mpr (gu j).2
  have S0:0≤S:=sum_nonneg fun i _=>s0 i
  have t1(j):t j≤1:=by dsimp [t,s];linarith [(gu j).1,(show 0≤2*a/(p:ℝ) by positivity)]
  have s1(j):s j≤1:=by dsimp [s];linarith [(gu j).1]
  have gs (j):|g j|≤exp (-(1*s j)):=by
    rw [abs_of_nonneg (gu j).1]
    apply le_trans _ (Real.add_one_le_exp _);dsimp [s];linarith
  have gt (j):|g j|≤exp (-((1/2:ℝ)*t j)):=by
    apply (gs j).trans (Real.exp_le_exp.mpr _)
    apply neg_le_neg
    calc (1/2:ℝ)*t j ≤ (1/2:ℝ)*s j:=by
           apply mul_le_mul_of_nonneg_left _ (by norm_num);exact sub_le_self _ (by positivity)
         _ ≤ 1*s j:=mul_le_mul_of_nonneg_right (by norm_num) (s0 j)
  have et (j):|g j+e j|≤exp (-((1/2:ℝ)*t j)):=by
    simp only [e,add_sub_cancel,abs_of_nonneg (fu j)]
    apply le_trans _ (Real.add_one_le_exp _)
    have :=(le_abs_self _).trans (ea j)
    change _ ≤ -(1/2*(1-g j-2*a/(p:ℝ)))+1
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr (gu j).2)]
  have A: (∑j,|e j|)≤a*(S+1):=by
    apply (Finset.sum_le_sum (fun j _=>ea j)).trans_eq
    simp [S,s,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,hp0.ne']
  have B: (∑j,|e j-c j|)≤b*(S+1):=by
    apply (Finset.sum_le_sum (fun j _=>eb j)).trans_eq
    simp [S,s,←Finset.mul_sum,Finset.sum_add_distrib,hp0.ne']
  have T:total t J=S-2*a:=by
    dsimp only [J];rw [lsum];simp [S,t,Finset.sum_sub_distrib,hp0.ne',div_eq_mul_inv,mul_left_comm] <;> field_simp
  have R:=perturbation_remainder t1 gt et J
  have C:=linear_le_exp (a:=1) (by norm_num) s1 gs (fun j=>e j-c j) J
  rw [←linear_difference] at C
  rw [T] at R
  simp only [J,lsum,lprod,show (fun j=>g j+e j)=f by funext j;simp [e]] at R
  simp only [J,lsum,one_mul] at C
  have absA:=Finset.sum_nonneg (s:=Finset.univ) (fun j _=>abs_nonneg (e j))
  have decay: S+1≤4*exp (S/4):=by linarith [add_one_le_exp (S/4)]
  have c1:exp (1-S)*(S+1)≤4*exp 2:=by
    calc _≤exp (1-S)*(4*exp (S/4)):=mul_le_mul_of_nonneg_left decay (exp_pos _).le
         _=4*exp (1-S+S/4):=by rw [exp_add];ring
         _≤_:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have c2: exp (1-(S-2*a)/2)*(S+1)^2≤16*exp 2:=by
    have pdec:=pow_le_pow_left₀ (show 0≤S+1 by linarith) decay 2
    calc _≤exp (1-(S-2*a)/2)*(4*exp (S/4))^2:=mul_le_mul_of_nonneg_left pdec (exp_pos _).le
         _=16*exp (1-(S-2*a)/2+S/4+S/4):=by rw [exp_add,exp_add];ring
         _≤_:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have R' : |(∏j,f j)-(∏j,g j)-linear g e J|≤16*exp 2*a^2/2:=by
    apply R.trans
    have aa:=pow_le_pow_left₀ absA A 2
    calc _≤exp (1-(S-2*a)/2)*(a*(S+1))^2/2:=by gcongr
         _=exp (1-(S-2*a)/2)*(S+1)^2*a^2/2:=by ring
         _≤_:=by gcongr
  have C':|linear g e J-linear g c J|≤4*exp 2*b:=by
    apply C.trans
    calc _≤exp (1-S)*(b*(S+1)):=mul_le_mul_of_nonneg_left B (exp_pos _).le
         _=exp (1-S)*(S+1)*b:=by ring
         _≤_:=mul_le_mul_of_nonneg_right c1 b0
  calc _≤|(∏j,f j)-(∏j,g j)-linear g e J|+|linear g e J-linear g c J|:=abs_sub_le ..
       _≤_:= (add_le_add R' C').trans (by nlinarith [mul_nonneg (exp_pos 2).le b0,mul_nonneg (exp_pos 2).le (sq_nonneg a)])

theorem weightedOriginal {n p:ℕ}(hp:0<p)(P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(I:Fin p→Set ℝ)(hI:∀j,MeasurableSet (I j))
    (g c:Fin p→ℝ){a b:ℝ}(a0:0≤a)(a1:a≤1/2)(b0:0≤b)(gu:∀j,g j∈Set.Icc 0 1)
    (ea:∀j,|scalarMass n (μ j) (I j)-g j|≤a*(1-g j+(p:ℝ)⁻¹))
    (eb:∀j,|scalarMass n (μ j) (I j)-g j-c j|≤b*(1-g j+(p:ℝ)⁻¹)):
    |rectangleMass P n (univ.pi I)-(∏j,g j)-linear g c (List.ofFn id)|≤16*exp 2*(b+a^2):=by
  rw [original_mass P μ pop I hI]
  exact weightedProduct hp _ _ _ a0 a1 b0 (fun _=>ENNReal.toReal_nonneg) gu ea eb

end SelfNormalized.IndependentExpansion
