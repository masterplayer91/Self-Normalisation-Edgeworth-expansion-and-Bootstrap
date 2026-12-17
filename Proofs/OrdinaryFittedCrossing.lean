import OrdinaryFoldCrossing
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments EmpiricalCalibration FiniteEmpiricalQuantile

/-- Exact coverage transfer for the finite empirical resampling experiment.
On the retained sample the fitted Gaussian face is Taylor-expanded once.
The error pays for both the random empirical quantile width and the nonlinear
face remainder. Either may depend on the full sample. The folds may have
different cardinalities. -/
theorem fitted_fold_coverage {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n p:ℕ} [NeZero n] [NeZero p] (P:RowLaw p) (data:(X×Y)≃ᵐRows n p)
    (pres:MeasurePreserving data (μ.prod ν) (Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))))
    (f:Fin p→X→ℝ) (g:Fin p→Y→ℝ) (w:X→ℝ) (v:Y→ℝ) (t:Fin p→ℝ)
    (a h C e:ℝ)(ap:0<a)(ab:a≤1)(hp:0<h)
    (q d:X×Y→ℝ)(bad:Set (X×Y))
    (mf:∀j,Measurable (f j))(mg:∀j,Measurable (g j))(mw:Measurable w)(mv:Measurable v)
    (iw:Integrable w μ)(iv:Integrable v ν)(pw:∀x,0≤w x)(pv:∀y,0≤v y)
    (sf:∀j t z,0≤z→μ.real {x| |f j x-t|≤z}≤C*z+e)
    (sg:∀j t z,0≤z→ν.real {y| |g j y-t|≤z}≤C*z+e)
    (bracket:∀z∉bad,empirical (data z) {y|maximum .upper y≤q z-d z}<a ∧
       a≤empirical (data z) {y|maximum .upper y≤q z+d z})
    (denom:∀z∉bad,∀j,0<columnNorm (data z) j)
    (linear:∀z∉bad,∀j,
       |(h*∑k,data z k j - h*columnNorm (data z) j*q z) -
             (f j z.1+g j z.2-t j)| + h*columnNorm (data z) j*d z ≤ w z.1+v z.2):
    |coverage P (empiricalSingle (n:=n) .upper) a-a|≤
      |(μ.prod ν).real {z:X×Y|∀j,f j z.1+g j z.2≤t j}-a|+(μ.prod ν).real bad+
      (p:ℝ)*(2*C*((∫x,w x ∂μ)+(∫y,v y ∂ν))+2*e):=by
  classical
  let D:=μ.prod ν
  let E:={z:X×Y|empiricalSingle .upper (data z) a}
  let F:={z:X×Y|∀j,f j z.1+g j z.2≤t j}
  let S:={z:X×Y|∃j,|f j z.1+g j z.2-t j|≤w z.1+v z.2}
  have agreement(z:X×Y)(good:z∉bad)(away:z∉S):z∈E ↔ z∈F:=by
    let x:=data z
    let V:=fun i:Fin n→Fin n=>maximum .upper (selected x i)
    let k:=left V a
    have lo:q z-d z<k:=(lt_left_iff V _ ap ab).2 (bracket z good).1
    have hi:k≤q z+d z:=(left_le_iff V _ ap ab).2 (bracket z good).2
    have qdiff:|q z-k|≤d z:=abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩
    change maximum .upper x≤k ↔ ∀j,f j z.1+g j z.2≤t j
    rw [maximum_le_iff]
    refine forall_congr' ?_
    intro j
    let b:=columnNorm x j
    have bp:0<b:=denom z good j
    let m:=h*∑i,x i j
    let ℓ:=f j z.1+g j z.2-t j
    have localBound:|(m-h*b*q z)-ℓ|+h*b*d z≤w z.1+v z.2:=linear z good j
    have distant:w z.1+v z.2 < |ℓ|:=lt_of_not_ge (fun near=>away ⟨j,near⟩)
    have atK:|(m-h*b*k)-ℓ|≤w z.1+v z.2:=by
      rw [show m-h*b*k-ℓ=(m-h*b*q z-ℓ)+(h*b)*(q z-k) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_pos (mul_pos hp bp)]
      exact (add_le_add_left (mul_le_mul_of_nonneg_left qdiff (mul_pos hp bp).le) _).trans localBound
    have signIff:(m-h*b*k≤0)↔ℓ≤0:=by
      constructor
      · intro observed;by_contra no
        have lp:=lt_of_not_ge no
        rw [abs_of_pos lp] at distant
        linarith only [(abs_le.mp atK).1,observed,distant]
      · intro ref
        rw [abs_of_nonpos ref] at distant
        linarith only [(abs_le.mp atK).2,ref,distant]
    change ((∑i,x i j)/b≤k)↔f j z.1+g j z.2≤t j
    rw [div_le_iff₀ bp,←sub_nonpos,←sub_nonpos (b:=t j)]
    change ((∑i,x i j)-k*b≤0)↔ℓ≤0
    have eqn:h*((∑i,x i j)-k*b)=m-h*b*k:=by dsimp [m];ring
    rw [←eqn] at signIff
    constructor
    · intro val;exact signIff.mp (mul_nonpos_of_nonneg_of_nonpos hp.le val)
    · intro val;by_contra no
      exact (not_lt_of_ge (signIff.mpr val)) (mul_pos hp (lt_of_not_ge no))
  have inc₁:E⊆F∪(bad∪S):=by
    intro z zE;by_cases g:z∈bad
    · exact Or.inr (Or.inl g)
    by_cases s:z∈S
    · exact Or.inr (Or.inr s)
    exact Or.inl ((agreement z g s).mp zE)
  have inc₂:F⊆E∪(bad∪S):=by
    intro z zF;by_cases g:z∈bad
    · exact Or.inr (Or.inl g)
    by_cases s:z∈S
    · exact Or.inr (Or.inr s)
    exact Or.inl ((agreement z g s).mpr zF)
  have mass:(D.real E)=coverage P (empiricalSingle (n:=n) .upper) a:=by
    unfold coverage;rw [←pres.map_eq,data.measurableEmbedding.map_apply];rfl
  have eb:D.real E≤D.real F+(D.real bad+D.real S):=(measureReal_mono inc₁).trans
    ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  have fb:D.real F≤D.real E+(D.real bad+D.real S):=(measureReal_mono inc₂).trans
    ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  have charge:D.real S≤(p:ℝ)*(2*C*((∫x,w x ∂μ)+(∫y,v y ∂ν))+2*e):=by
    simpa only [Fintype.card_fin] using fold_crossings μ ν f g w v t C e mf mg mw mv iw iv pw pv sf sg
  rw [←mass];change |D.real E-a|≤|D.real F-a|+D.real bad+_
  obtain ⟨b₁,b₂⟩:=abs_le.mp (le_refl |D.real F-a|)
  apply abs_le.mpr;constructor <;> linarith only [eb,fb,charge,b₁,b₂]

end SelfNormalized.OrdinaryCLT
