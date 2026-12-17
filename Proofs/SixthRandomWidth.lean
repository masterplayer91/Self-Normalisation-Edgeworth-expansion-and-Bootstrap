import FirstPhysicalRank
import FrozenRankCrossing

open MeasureTheory Real Set Filter
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OrdinaryCLT

theorem average_glue_le {p m k:ℕ}[NeZero m][NeZero k](x:Rows m p)(y:Rows k p):
    samplePower (glue m k (x,y)) 6≤samplePower x 6+samplePower y 6:=by
  let f:=fun v:Vec p=>∑j,|v j|^6
  let U:=∑i,f (x i);let V:=∑i,f (y i)
  have u:0≤U:=by dsimp [U,f];positivity
  have v:0≤V:=by dsimp [V,f];positivity
  have mp:0<(m:ℝ):=Nat.cast_pos.mpr (NeZero.pos m)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (NeZero.pos k)
  change (∑i,f (glue m k (x,y) i))/((m+k:ℕ):ℝ)≤U/m+V/k
  rw [sum_glue,Nat.cast_add,add_div]
  apply add_le_add (div_le_div_of_nonneg_left u mp (by linarith)) (div_le_div_of_nonneg_left v kp (by linarith))

/-- Transfer a fixed-width bound for each frozen half of the single physical
sample to the actual price strip.  The two summands of the width are
functions of the *same* sample as the fitted boundary. -/
theorem sixth_width_crossing {p m k:ℕ}[NeZero m][NeZero k](P:RowLaw p){M L e c W:ℝ}
    (mom:momentBound P 6 M)(lp:0≤L)(ep:0≤e)(cp:0<c)(wp:0≤W)
    (E:Set (Rows (m+k) p))(mE:MeasurableSet E)(F:Rows (m+k) p→ℝ)(mf:Measurable F):
    let μ:=Measure.pi (fun _:Fin m=>(P:Measure (Vec p)))
    let ν:=Measure.pi (fun _:Fin k=>(P:Measure (Vec p)))
    let n:ℝ:=(m+k:ℕ)
    (∀ᵐx ∂μ,RankChart ν ((fun y=>glue m k (x,y)) ⁻¹' E) (fun y=>F (glue m k (x,y))) L (e/n^2) c) →
    (∀ᵐy ∂ν,RankChart μ ((fun x=>glue m k (x,y)) ⁻¹' E) (fun x=>F (glue m k (x,y))) L (e/n^2) c) →
    (Measure.pi (fun _:Fin (m+k)=>(P:Measure (Vec p)))).real (E∩{x| |F x|≤W*sixthPrice x})≤
      (4*(2*L+2/c)*W*(1+(p:ℝ)*M)+4*e)/n^2:=by
  intro μ ν n fx fy
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure ν:=Measure.pi.instIsProbabilityMeasure _
  let w₁:=fun x:Rows m p=>W*(1+samplePower x 6)/n^2
  let w₂:=fun y:Rows k p=>W*(1+samplePower y 6)/n^2
  have wm {j:ℕ} : Measurable (fun x:Rows j p=>W*(1+samplePower x 6)/n^2):=by unfold samplePower;fun_prop
  have nonneg{j:ℕ}(x:Rows j p):0≤W*(1+samplePower x 6)/n^2:=by unfold samplePower;positivity
  have sumint (j:ℕ)[NeZero j]:
      let Q:=Measure.pi (fun _:Fin j=>(P:Measure (Vec p)))
      let w:=fun x:Rows j p=>W*(1+samplePower x 6)/n^2
      Integrable w Q ∧ (∫x,w x ∂Q)≤W*(1+(p:ℝ)*M)/n^2:=by
    intro Q w
    haveI:IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
    obtain ⟨ii,bd⟩:=integrated_samplePower (n:=j) P mom
    refine ⟨(((integrable_const (μ:=Q) (1:ℝ)).add ii).const_mul W).div_const _,?_⟩
    dsimp only [w]
    rw [integral_div,integral_const_mul,integral_add (integrable_const _) ii,integral_const,measureReal_univ_eq_one,one_smul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left bd _) wp) (sq_nonneg _)
  let T:=glue (X:=Vec p) m k
  let V:=T ⁻¹' E
  have z:=two_fold_rank_crossing μ ν V (T.measurable mE) (F∘T) (mf.comp T.measurable)
    w₁ w₂ wm wm (sumint m).1 (sumint k).1 nonneg nonneg lp (div_nonneg ep (sq_nonneg _)) cp fx fy
  have incl: T ⁻¹' (E∩{x| |F x|≤W*sixthPrice x})⊆V∩{z| |(F∘T) z|≤w₁ z.1+w₂ z.2}:=by
    rintro ⟨x,y⟩ ⟨ea,fb⟩;refine ⟨ea,?_⟩
    change |F (T (x,y))|≤w₁ x+w₂ y
    change |F (T (x,y))|≤W*sixthPrice (T (x,y)) at fb
    apply fb.trans
    change W*((1+samplePower (glue m k (x,y)) 6)/n^2)≤W*(1+samplePower x 6)/n^2+W*(1+samplePower y 6)/n^2
    rw [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have b:=mul_le_mul_of_nonneg_left (average_glue_le x y) wp
    linarith only [b,wp,mul_add W (samplePower x 6) (samplePower y 6),mul_add W 1 (samplePower x 6),mul_add W 1 (samplePower y 6),mul_add W 1 (samplePower (glue m k (x,y)) 6),mul_one W]
  have zs: (μ.prod ν).real (T ⁻¹' (E∩{x| |F x|≤W*sixthPrice x}))≤_ :=(measureReal_mono incl).trans z
  have exactLaw:(μ.prod ν).real (T ⁻¹' (E∩{x| |F x|≤W*sixthPrice x}))=
      (Measure.pi (fun _:Fin (m+k)=>(P:Measure (Vec p)))).real (E∩{x| |F x|≤W*sixthPrice x}):=by
    rw [←(glue_preserves (P:Measure (Vec p)) m k).map_eq];simp only [Measure.real,MeasurableEquiv.map_apply];rfl
  rw [exactLaw] at zs
  have vd:0≤2*(2*L+2/c):=by positivity
  have zz:=(add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (sumint m).2 (sumint k).2) vd) (4*(e/n^2)))
  exact zs.trans (zz.trans_eq (by ring))
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.sixth_width_crossing
