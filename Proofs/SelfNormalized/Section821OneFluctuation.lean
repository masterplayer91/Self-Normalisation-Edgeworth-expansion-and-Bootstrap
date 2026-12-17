import SelfNormalized.Section821OneCubic

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

variable {M₆:ℝ}
def triBill (x:Rows n p) (j:Fin p):=
  (av id x j)^2+34/(n:ℝ)*blockFourth (fun _:Fin 1=>j) x

theorem tri_aux (a b c x y z:ℝ):
    |(a-x)*(b-y)*(c-z)-a*b*c|≤
    (x^2+2*(a^4+(a-x)^4))+(y^2+2*(b^4+(b-y)^4))+(z^2+2*(c^4+(c-z)^4)):=by
  have h(u v w:ℝ):|u*v*w|≤u^2+v^4+w^4:=by
    apply abs_le.mpr
    constructor <;>linarith only [sq_nonneg (u-v*w),sq_nonneg (u+v*w),sq_nonneg (v^2-w^2),
      sq_nonneg u,sq_nonneg (v*w)]
  have q:=abs_le.mp (h x (b-y) (c-z))
  have r:=abs_le.mp (h y a (c-z))
  have s:=abs_le.mp (h z a b)
  apply abs_le.mpr
  constructor <;>linarith only [q.1,q.2,r.1,r.2,s.1,s.2,sq_nonneg ((a-x)^2),
    sq_nonneg ((b-y)^2),sq_nonneg (b^2),sq_nonneg (c^2)]

def triRow (x:Rows n p) (j:Fin p) (i:Fin n):=
  (av id x j/√n)^2+2*((x i j/√n)^4+(centeredDesign id x i j)^4)

theorem tri_sum [NeZero n] (x:Rows n p) (j:Fin p):
    (∑i,triRow x j i)≤triBill x j:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have q:(√(n:ℝ))^4=(n:ℝ)^2:=by
    rw [show (√(n:ℝ))^4=((√(n:ℝ))^2)^2 by ring,sq_sqrt np.le]
  have h:(∑i,(centeredDesign id x i j)^4) ≤ 16*(∑i,x i j^4)/(n:ℝ)^2:=
    centered_fourth (fun i=>x i j)
  have e:(∑i,(x i j/√n)^4)=(∑i,x i j^4)/(n:ℝ)^2:=by simp only [div_pow,q,←sum_div]
  unfold triRow triBill
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,sq_sqrt np.le,
    mul_div_cancel₀ _ np.ne',←mul_sum,sum_add_distrib,e]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by norm_num:(0:ℝ)≤2)).trans_eq ?_
  simp [blockFourth];ring

theorem skew_sub [NeZero n] (x:Rows n p) (w:Vec n) (j l r:Fin p):
    |(∑i,c3 (resample x w) j l r i)-(∑i,c3 x j l r i)|≤
    triBill (resample x w) j + triBill (resample x w) l + triBill (resample x w) r +
    |skewNoise x w j l r|:=by
  let y:=resample x w
  have aux(i:Fin n):
      |c3 y j l r i-(c3 x j l r i+c3 x j l r i*(w i^3-1))|≤
      triRow y j i+triRow y l i+triRow y r i:=by
    have a(h:Fin p):centeredDesign id y i h=y i h/√n-av id y h/√n:=by
      simp [centeredDesign,av,sub_div]
    have b(h:Fin p):y i h/√n=w i*centeredDesign id x i h:=by simp [y,resample,centeredDesign,mul_div_assoc]
    have m:c3 x j l r i+c3 x j l r i*(w i^3-1)=y i j/√n*(y i l/√n)*(y i r/√n):=by
      simp only [b,c3];ring
    rw [m]
    simp only [c3,triRow,a]
    exact tri_aux ..
  have u:=sum_le_sum (s:=univ) fun i _=>aux i
  rw [sum_add_distrib,sum_add_distrib] at u
  have g:=(abs_sum_le_sum_abs ..).trans (u.trans (add_le_add (add_le_add (tri_sum y j)
    (tri_sum y l)) (tri_sum y r)))
  rw [sum_sub_distrib,sum_add_distrib] at g
  refine (abs_sub_le _ ((∑i,c3 x j l r i)+skewNoise x w j l r) _).trans ?_
  rw [add_sub_cancel_left];exact add_le_add g le_rfl

theorem tri_charge [NeZero n] {P:ProbabilityMeasure (Vec p)} (wt:weightClass ν B)
    (data:dataClass P M κ U) (j:Fin p):
    Charge ((sample P n).prod (sample ν n)) (fun z=>triBill (resample z.1 z.2) j)
      ((1+34*(16*B^4*M))/n):=by
  have h:=(refit_mean_charge (n:=n) wt data id j).add
    ((refit_fourth wt data (fun _:Fin 1=>j)).mul (by positivity:0≤34/(n:ℝ)))
  exact ⟨h.meas,h.nn,h.int,h.est.trans_eq (by push_cast;ring)⟩

/-- The centered third moments at the two passes differ by O(1/n)
in L¹ on the normalization of the skew expansion, uniformly in all
indices including repetitions. -/
theorem skew_fluctuation [NeZero n] {P:ProbabilityMeasure (Vec p)}
    (wt:weightClass ν B) (match3:Matches ν) (data:dataClass6 P M κ U M₆) (j l r:Fin p):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>|(∑i,c3 (resample z.1 z.2) j l r i)-(∑i,c3 z.1 j l r i)|)
      ((3*(1+34*(16*B^4*M))+√((B^3+1)^2*(384*M₆)))/n):=by
  let μ:=(sample P n).prod (sample ν n)
  have v:=skew_variance (n:=n) wt match3 data j l r
  have m:Section813.MeanLe μ (fun z=>skewNoise z.1 z.2 j l r^2) ((B^3+1)^2*(384*M₆/n^2)):=
    ⟨v.int,v.est⟩
  have fm:Measurable (fun z:Rows n p×Vec n=>skewNoise z.1 z.2 j l r):=by
    unfold skewNoise c3 centeredDesign;fun_prop
  have a:=m.abs_of_sq fm
  have b:Charge μ (fun z=>|skewNoise z.1 z.2 j l r|) (√((B^3+1)^2*(384*M₆))/n):=by
    refine ⟨fm.abs,fun _=>abs_nonneg _,a.integrable,a.le.trans_eq ?_⟩
    rw [←mul_div_assoc,Real.sqrt_div' _ (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)]
  have h:=(((tri_charge (n:=n) wt data.1 j).add (tri_charge wt data.1 l)).add
    (tri_charge wt data.1 r)).add b
  have g:=RefitGram.charge_mono h
    (show Measurable (fun z:Rows n p×Vec n=>|(∑i,c3 (resample z.1 z.2) j l r i)-
      (∑i,c3 z.1 j l r i)|) by unfold c3 centeredDesign resample;fun_prop)
    (fun _=>abs_nonneg _) (fun _=>skew_sub ..)
  exact ⟨g.meas,g.nn,g.int,g.est.trans_eq (by ring)⟩

#print axioms skew_fluctuation

end OrdinaryWildThreeHalves.EvenFit.One
