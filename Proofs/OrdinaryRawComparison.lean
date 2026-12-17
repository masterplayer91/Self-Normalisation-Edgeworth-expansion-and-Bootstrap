import OrdinaryRegularFit
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalMoments

/-- The diagonal Taylor coefficient for the raw comparison, as opposed
to the full cross-scatter coefficients of a fitted cutoff. -/
def rawCoeff {p:ℕ}(t:ℝ)(j i k:Fin p):ℝ:=if i=j ∧ k=j then t/2 else 0

/-- For a fixed threshold the root denominator has a global quadratic
Taylor remainder. The exact joint law may be atomic. -/
theorem raw_linear_strip {p m k:ℕ}[NeZero p](P:RowLaw p)(std:standardRows P){h r:ℝ}
    (hp:0<h)(hs:((m+k:ℕ):ℝ)*h^2=1)(rp:0<r)(rb:r≤1/32)(z:Rows m p×Rows k p)
    (good:z∉badFit P h r)(t:ℝ)(j:Fin p):
    let x:=glue m k z;let Y:=faceRow P (rawCoeff t) h
    |h*(∑i,x i j)-h*columnNorm x j*t-
      (h*(∑i,Y (z.1 i) j)+h*(∑i,Y (z.2 i) j)-t)| ≤
      |t| *foldWidth P h z.1+|t| *foldWidth P h z.2:=by
  intro x Y
  have ⟨u,_,_,_,_,_,_⟩:=regular_fit (M:=0) P std hp hs rp rb z good
  have val:= (sample_mark_id P hs z u j j).1
  change rawSecond h x j j=_ at val
  let E:=foldWidth P h z.1+foldWidth P h z.2
  have eff (s:ℕ)(w:Rows s p):(∑i,∑k',rawCoeff t j i k'*scatterMark P h i k' w)=(t/2)*scatterMark P h j j w:=by
    classical
    simp [rawCoeff,ite_mul,ite_and]
  have sum:(∑i,x i j)=(∑i,mask h (z.1 i) j)+(∑i,mask h (z.2 i) j):=by
    rw [←sum_glue z (fun y=>mask h y j)];simp_rw [u];rfl
  dsimp only [Y];rw [faceSum,faceSum,eff,eff,sum,rawSecond_norm x hp]
  have err:=EmpiricalActual.sqrt_error (v:=rawSecond h x j j) (by
    dsimp [rawSecond];exact mul_nonneg (sq_nonneg h) (Finset.sum_nonneg (fun i _=>mul_self_nonneg _)))
  have b1:= (fold_mark_dominates P hp z.1 j j).1
  have b2:= (fold_mark_dominates P hp z.2 j j).1
  have diag:= (std j).2;rw [diag] at val
  have sq:(rawSecond h x j j-1)^2/2≤E:=by
    dsimp [E];rw [val];nlinarith only [b1,b2,sq_nonneg (scatterMark P h j j z.1-scatterMark P h j j z.2)]
  let V:=rawSecond h x j j
  have idt:
    h*((∑i,mask h (z.1 i) j)+(∑i,mask h (z.2 i) j))-sqrt V*t-
      (h*(∑i,mask h (z.1 i) j)-t/2*scatterMark P h j j z.1+
        (h*(∑i,mask h (z.2 i) j)-t/2*scatterMark P h j j z.2)-t)=
      -t*(sqrt V-1-(V-1)/2):=by dsimp only [V];rw [val];ring
  rw [idt,abs_mul,abs_neg,←mul_add]
  exact mul_le_mul_of_nonneg_left (err.trans sq) (abs_nonneg t)

/-- Actual raw deterministic-threshold self-normalized CDF versus its
linearized law. All smoothing of the root/linear disagreement comes from the
third absolute moment of the transformed iid row, with the two halves and
the good event evaluated under the actual generating measure. -/
theorem raw_comparison {p m k:ℕ}[NeZero p](P:RowLaw p){M h r α J:ℝ}
    (std:standardRows P)(mom:momentBound P 3 M)(hp:0<h)(hs:((m+k:ℕ):ℝ)*h^2=1)
    (rp:0<r)(rb:r≤1/32)(ap:0<α)(mp:0<m)(kp:0<k)
    (hm:α≤(m:ℝ)*h^2)(hk:α≤(k:ℝ)*h^2)(t:ℝ)
    (b v:Fin p→ℝ):
    let μ:=(P:Measure (Vec p));let Y:=faceRow P (rawCoeff t) h;let x:=glue (X:=Vec p) m k
    let M₁:=Measure.pi (fun _:Fin m=>μ);let M₂:=Measure.pi (fun _:Fin k=>μ);let Q:=M₁.prod M₂
    let T(r:ℕ)(j:Fin p)(z:Rows r p):=h*∑i,Y (z i) j
    (∀j,Integrable (fun x=>Y x j-b j) μ ∧ Integrable (fun x=>(Y x j-b j)^2) μ ∧
       Integrable (fun x=>|Y x j-b j|^3) μ ∧ (∫x,Y x j-b j ∂μ)=0 ∧
       1/2≤v j ∧ v j≤2 ∧ (∫x,(Y x j-b j)^2 ∂μ)=v j ∧ (∫x,|Y x j-b j|^3 ∂μ)≤J)→
    let A:=2*sqrt (Real.pi/(α*(1/2)/4))
    |(Measure.pi (fun _:Fin (m+k)=>μ)).real {z|maximum .upper z≤t}-
      Q.real {z:Rows m p×Rows k p|∀j,T m j z.1+T k j z.2≤t}|≤
      h*((p:ℝ)*M)+2*foldBudget p M h/r+
        (p:ℝ)*(8*A*|t| *foldBudget p M h+2*A*h*(sqrt 2+32*J)):=by
  intro μ Y x M₁ M₂ Q T input A
  letI:IsProbabilityMeasure μ:=P.2
  letI:IsProbabilityMeasure M₁:=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure M₂:=Measure.pi.instIsProbabilityMeasure _
  have Yme:Measurable Y:=faceRow_meas P _ _
  have Yj(j:Fin p):Measurable (fun y=>Y y j):=(measurable_pi_apply _).comp Yme
  have mt(s j):Measurable (T s j):=by dsimp only [T];fun_prop
  let E:={z:Rows m p×Rows k p|maximum .upper (x z)≤t}
  let F:={z:Rows m p×Rows k p|∀j,T m j z.1+T k j z.2≤t}
  let w(s:ℕ)(z:Rows s p):=|t| *foldWidth P h z
  let S:={z:Rows m p×Rows k p|∃j,|T m j z.1+T k j z.2-t|≤w m z.1+w k z.2}
  let bad:=badFit (m:=m) (k:=k) P h r
  have agreement(z:Rows m p×Rows k p)(g:z∉bad)(ns:z∉S):z∈E↔z∈F:=by
    change maximum .upper (x z)≤t ↔ ∀j,T m j z.1+T k j z.2≤t
    rw [maximum_le_iff];refine forall_congr' ?_;intro j
    let ℓ:=T m j z.1+T k j z.2-t;let c:=columnNorm (x z) j
    have near:=raw_linear_strip P std hp hs rp rb z g t j
    change |h*(∑i,x z i j)-h*c*t-ℓ|≤w m z.1+w k z.2 at near
    have away:w m z.1+w k z.2 < |ℓ|:=lt_of_not_ge (fun e=>ns ⟨j,e⟩)
    have denom:0<c:=((regular_fit (M:=M) P std hp hs rp rb z g).2.2.2.2.2.1 j).2.2.2.1
    change (∑i,x z i j)/c≤t ↔ T m j z.1+T k j z.2≤t
    rw [div_le_iff₀ denom,←sub_nonpos (b:=t)];change ((∑i,x z i j)≤t*c)↔ ℓ≤0
    constructor
    · intro obs;by_contra no;have p:=lt_of_not_ge no
      rw [abs_of_pos p] at away
      nlinarith only [(abs_le.mp near).1,away,mul_le_mul_of_nonneg_left obs hp.le]
    · intro ref;by_contra no
      rw [abs_of_nonpos ref] at away
      nlinarith only [(abs_le.mp near).2,away,mul_lt_mul_of_pos_left (lt_of_not_ge no) hp]
  have incl₁:E⊆F∪(bad∪S):=by
    intro z he;by_cases gb:z∈bad;exact Or.inr (Or.inl gb)
    by_cases ss:z∈S;exact Or.inr (Or.inr ss)
    exact Or.inl ((agreement z gb ss).mp he)
  have incl₂:F⊆E∪(bad∪S):=by
    intro z he;by_cases gb:z∈bad;exact Or.inr (Or.inl gb)
    by_cases ss:z∈S;exact Or.inr (Or.inr ss)
    exact Or.inl ((agreement z gb ss).mpr he)
  have err:|Q.real E-Q.real F|≤Q.real bad+Q.real S:=by
    have h1:Q.real E≤Q.real F+(Q.real bad+Q.real S):=(measureReal_mono incl₁).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
    have h2:Q.real F≤Q.real E+(Q.real bad+Q.real S):=(measureReal_mono incl₂).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
    exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have mass:(Measure.pi (fun _:Fin (m+k)=>μ)).real {z|maximum .upper z≤t}=Q.real E:=by
    rw [←(glue_preserves μ m k).map_eq];simp only [Measure.real,(glue m k).measurableEmbedding.map_apply];rfl
  obtain ⟨wm,wp,wi,we⟩:=foldWidth_budget P std mom hp mp (Nat.le_add_right m k) hs
  obtain ⟨vm,vp,vi,ve⟩:=foldWidth_budget P std mom hp kp (Nat.le_add_left k m) hs
  have strip(s:ℕ)(portion:α≤(s:ℝ)*h^2)(j c u)(up:0≤u):
      (Measure.pi (fun _:Fin s=>μ)).real {z| |T s j z-c|≤u}≤ (2*A)*u+A*h*(sqrt 2+32*J):=by
    obtain ⟨i1,i2,i3,ze,ss,kk,vv,jj⟩:=input j
    apply (uncentered_iid_strip μ _ _ (Yj j) i1 i2 i3 ze (by norm_num:0<(1/2:ℝ)) ss kk vv jj hp ap s portion c u up).trans_eq
    dsimp only [A];ring
  have charge:=fold_crossings M₁ M₂ (T m) (T k) (w m) (w k) (fun _=>t) (2*A) (A*h*(sqrt 2+32*J))
    (mt m) (mt k) (measurable_const.mul wm) (measurable_const.mul vm) (wi.const_mul _) (vi.const_mul _)
    (fun z=>mul_nonneg (abs_nonneg _) (wp z)) (fun z=>mul_nonneg (abs_nonneg _) (vp z)) (strip m hm) (strip k hk)
  change Q.real S≤_ at charge
  dsimp only [w] at charge;rw [integral_const_mul,integral_const_mul] at charge;simp only [Fintype.card_fin] at charge
  have apos:0≤A:=by dsimp [A];positivity
  have widths:(∫x,foldWidth P h x ∂M₁)+(∫x,foldWidth P h x ∂M₂)≤2*foldBudget p M h:=by change _≤foldBudget p M h at we ve;linarith
  have budget:Q.real S≤(p:ℝ)*(8*A*|t| *foldBudget p M h+2*A*h*(sqrt 2+32*J)):=by
    apply charge.trans;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left widths (mul_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) apos) (abs_nonneg t))]
  rw [mass];exact err.trans (add_le_add (badFit_cost P std mom hp rp mp kp hs) budget)
end SelfNormalized.OrdinaryCLT
