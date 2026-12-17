import SelfNormalized.Section821OneFluctuation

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

def thirdError (P:ProbabilityMeasure (Vec p)) (x:Rows n p) (j l r:Fin p):=
  |(∑i,c3 x j l r i)-Section813.popTriple P j l r/√n|

def originalCost (M M₆:ℝ):=3*(1+34*M)+√M₆
def jointCost (M M₆ B:ℝ):=originalCost M M₆+
  (3*(1+34*(16*B^4*M))+√((B^3+1)^2*(384*M₆)))

theorem tri_orig [NeZero n] {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (j:Fin p):
    Charge (sample P n) (fun x=>triBill x j) ((1+34*M)/n):=by
  let J:Fin 1→Fin p:=fun _=>j
  have c:=fourth_mark_mean (n:=n) P J (S:=M) (fun i=>(data.1 (J i)).2.2)
  have u:Charge (sample P n) (blockFourth J) M:=
    ⟨by unfold blockFourth;fun_prop,block_nn _,c.1,by simpa using c.2⟩
  have h:=(RefitGram.av_charge data id j).add (u.mul (show 0≤34/(n:ℝ) by positivity))
  exact ⟨h.meas,h.nn,h.int,h.est.trans_eq (by ring)⟩

theorem third_charge [NeZero n] {P:ProbabilityMeasure (Vec p)} (data:dataClass6 P M κ U M₆)
    (j l r:Fin p):Charge (sample P n) (fun x=>thirdError P x j l r)
      (originalCost M M₆/n):=by
  let f:=fun y:Vec p=>y j*y l*y r
  let g:=fun x:Rows n p=>(∑i,f (x i))/n-Section813.popTriple P j l r
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have d:=Section813.rowMoment_triple data j l r
  have h:Charge (sample P n) (fun x=>g x^2) (M₆/n):=
    RefitGram.empirical P f d.meas d.sq.integrable d.sq.le
  have m:Section813.MeanLe (sample P n) (fun x=>g x^2) (M₆/n):=⟨h.int,h.est⟩
  have gm:Measurable g:=by unfold g f;fun_prop
  have a:=m.abs_of_sq gm
  have b:Charge (sample P n) (fun x=>1/√n*|g x|) (√M₆/n):=by
    have w:Charge (sample P n) (fun x=>|g x|) (√(M₆/n)):=
      ⟨gm.abs,fun _=>abs_nonneg _,a.integrable,a.le⟩
    have u:=w.mul (by positivity:0≤1/√(n:ℝ))
    refine ⟨u.meas,u.nn,u.int,u.est.trans_eq ?_⟩
    rw [Real.sqrt_div' _ np.le,div_mul_div_comm,one_mul,←sq,sq_sqrt np.le]
  have e:=(((tri_orig (n:=n) data.1 j).add (tri_orig data.1 l)).add (tri_orig data.1 r)).add b
  rw [show originalCost M M₆/n=(1+34*M)/n+(1+34*M)/n+(1+34*M)/n+√M₆/n
    by unfold originalCost;ring]
  refine RefitGram.charge_mono e (by unfold thirdError c3 centeredDesign;fun_prop)
    (fun _=>abs_nonneg _) ?_
  intro x
  let y:=fun i=>f (x i)/n/√n
  have aux(i:Fin n):|c3 x j l r i-y i|≤triRow x j i+triRow x l i+triRow x r i:=by
    have a(h:Fin p):centeredDesign id x i h=x i h/√n-av id x h/√n:=by
      simp [centeredDesign,av,sub_div]
    have q:y i=x i j/√n*(x i l/√n)*(x i r/√n):=by
      unfold y f
      rw [div_mul_div_comm,←sq,sq_sqrt np.le];ring
    rw [q];simp only [c3,triRow,a];exact tri_aux ..
  have u:=sum_le_sum (s:=univ) fun i _=>aux i
  rw [sum_add_distrib,sum_add_distrib] at u
  have v:=(abs_sum_le_sum_abs ..).trans (u.trans (add_le_add (add_le_add (tri_sum x j)
    (tri_sum x l)) (tri_sum x r)))
  rw [sum_sub_distrib] at v
  refine (abs_sub_le _ (∑i,y i) _).trans (add_le_add v ?_)
  simp only [y,←sum_div,←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  unfold g;exact le_of_eq (by ring)

theorem third_refit_charge [NeZero n] {P:ProbabilityMeasure (Vec p)}
    (wt:weightClass ν B) (match3:Matches ν) (data:dataClass6 P M κ U M₆)
    (j l r:Fin p):Charge ((sample P n).prod (sample ν n))
      (fun z=>thirdError P (resample z.1 z.2) j l r) (jointCost M M₆ B/n):=by
  have h:=(lift_charge (sample ν n) (third_charge (n:=n) data j l r)).add
    (skew_fluctuation wt match3 data j l r)
  rw [jointCost,add_div]
  refine RefitGram.charge_mono h (by unfold thirdError c3 centeredDesign resample;fun_prop)
    (fun _=>abs_nonneg _) ?_
  intro z;rw [add_comm]
  exact abs_sub_le ..

end OrdinaryWildThreeHalves.EvenFit.One
