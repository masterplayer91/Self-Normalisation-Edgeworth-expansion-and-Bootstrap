import SelfNormalized.Section840ChooseRate
import SelfNormalized.Section840SignedTarget
import SelfNormalized.Section839PopulationDensity
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open Motion Section811
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}


variable {Ω:Type*} [MeasurableSpace Ω]
def jitterLaw (k : ℕ) (v : ℝ≥0) : Measure (Vec k) := Measure.pi fun _ : Fin k => gaussianReal 0 v
def perturbed (X:Ω→Vec k) (v:ℝ≥0) (A:Set (Vec k)) : Set (Ω × Vec k) :=
  {z | X z.1 + √(v:ℝ) • z.2 ∈ A}
/- The Gaussian tail argument follows the box estimate in Section817BoxNoise. -/
private theorem gaussian_jitter_tail (v : ℝ≥0) (vp : 0<(v:ℝ)) {d : ℝ} (dn : 0≤d) :
    (gaussianReal 0 v).real {x | d≤|x|} ≤ 2*exp (-d^2/(2*(v:ℝ))) := by
  let μ := gaussianReal 0 v
  let t := d/(v:ℝ)
  have tn : 0≤t := div_nonneg dn vp.le
  have mg (s : ℝ) : mgf id μ s=exp ((v:ℝ)*s^2/2) := by
    simpa only [zero_mul,zero_add] using mgf_gaussianReal (μ:=0) (v:=v) (X:=id) (p:=μ) (by simp [μ]) s
  have it (s : ℝ) : Integrable (fun x => exp (s*id x)) μ := mgf_pos_iff.mp ((mg s).symm ▸ exp_pos _)
  have a := measure_ge_le_exp_mul_mgf (μ:=μ) (X:=id) d tn (it t)
  have b := measure_le_le_exp_mul_mgf (μ:=μ) (X:=id) (-d) (neg_nonpos.mpr tn) (it (-t))
  rw [mg,← Real.exp_add,show -t*d+(v:ℝ)*t^2/2 = -d^2/(2*(v:ℝ)) by dsimp only [t]; field_simp; ring] at a
  rw [mg,← Real.exp_add,show -(-t)*(-d)+(v:ℝ)*(-t)^2/2 = -d^2/(2*(v:ℝ)) by dsimp only [t]; field_simp; ring] at b
  have incl : {x:ℝ | d≤|x|} ⊆ {x | d ≤ id x} ∪ {x | id x≤ -d} := by
    intro x hx; change d≤|x| at hx
    by_cases h : 0≤x
    · exact Or.inl (abs_of_nonneg h ▸ hx)
    · rw [abs_of_neg (lt_of_not_ge h)] at hx; exact Or.inr (by change x≤ -d; linarith)
  exact (measureReal_mono (μ:=μ) incl).trans ((measureReal_union_le _ _).trans ((add_le_add a b).trans_eq (by ring)))

private theorem jitter_marginal {k : ℕ} (v : ℝ≥0) (j : Fin k) (S : Set ℝ) :
    (jitterLaw k v) {z | z j∈S} = (gaussianReal 0 v) S := by
  classical
  let f := fun i : Fin k => if i=j then S else univ
  have eq : {z:Vec k | z j∈S} = Set.univ.pi f := by
    ext z; simp only [Set.mem_setOf_eq,Set.mem_univ_pi]
    constructor
    · intro h i; by_cases e : i=j
      · subst i; simpa [f] using h
      · simp [f,e]
    · intro h; simpa [f] using h j
  rw [eq,jitterLaw,Measure.pi_pi]
  simp [f,apply_ite]

theorem jitter_exception {k : ℕ} (v : ℝ≥0) (vp : 0<(v:ℝ)) {d : ℝ} (dn : 0≤d) :
    (jitterLaw k v).real {z | ∃j, d≤|z j|} ≤ (k:ℝ)*2*exp (-d^2/(2*(v:ℝ))) := by
  let μ := jitterLaw k v
  let S := fun j : Fin k => {z : Vec k | d≤|z j|}
  have eq : {z : Vec k | ∃j, d≤|z j|}=⋃j,S j := by ext z; simp [S]
  have h (j) : μ.real (S j) ≤ 2*exp (-d^2/(2*(v:ℝ))) := by
    have a := jitter_marginal v j {x | d≤|x|}
    change (μ (S j)).toReal≤_
    change μ (S j)=_ at a
    rw [a]; exact gaussian_jitter_tail v vp dn
  rw [eq]
  apply (measureReal_iUnion_fintype_le (μ:=μ) S).trans
  apply (Finset.sum_le_sum (s:=univ) (fun j _ => h j)).trans_eq
  simp; ring




def blurred (μ:Measure Ω) (G:Set Ω) (X:Ω→Vec k) (v:ℝ≥0) (q:Vec k) :=
  (μ.prod (jitterLaw k 1)).real ((G ×ˢ Set.univ) ∩ perturbed X v (orthant q))

theorem blur_sandwich (μ:Measure Ω) [IsProbabilityMeasure μ] (G:Set Ω) (X:Ω→Vec k)
    {v:ℝ≥0} (vp:v≠0) {d:ℝ} (dn:0≤d) (t:ℝ) :
    blurred μ G X v (flatCut (t+d)) - noiseCost k v d ≤ μ.real (G ∩ {x|∀j,t<X x j}) ∧
    μ.real (G ∩ {x|∀j,t≤X x j}) ≤ blurred μ G X v (flatCut (t-d)) + noiseCost k v d := by
  let N:=jitterLaw k 1
  letI:IsProbabilityMeasure N:=inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _:Fin k=>gaussianReal 0 1))
  have pos:0<(v:ℝ):=NNReal.coe_pos.mpr (pos_of_ne_zero vp)
  have sp:=sqrt_pos.mpr pos
  let E:Set (Vec k):={y|∃j,d/√(v:ℝ)≤|y j|}
  let B:Set (Ω×Vec k):=Set.univ ×ˢ E
  let P:=μ.prod N
  have e:P.real B≤noiseCost k v d:=by
    have c:=jitter_exception (k:=k) 1 (by norm_num) (div_nonneg dn sp.le)
    change (μ.prod N (Set.univ ×ˢ E)).toReal≤_
    rw [Measure.prod_prod,measure_univ,one_mul]
    apply c.trans_eq
    unfold noiseCost
    rw [div_pow,sq_sqrt pos.le,NNReal.coe_one];congr 2;field_simp;exact Or.inl (mul_comm ..)
  have g(y:Ω×Vec k)(h:y∉B)(j:Fin k): |√(v:ℝ)*y.2 j|<d:=by
    have f: |y.2 j| < d/√(v:ℝ):=lt_of_not_ge (fun hh=>h ⟨mem_univ _,j,hh⟩)
    rw [abs_mul,abs_of_pos sp,mul_comm]
    exact (lt_div_iff₀ sp).mp f
  let F:=fun q=> (G ×ˢ (Set.univ:Set (Vec k))) ∩ perturbed X v (orthant (flatCut q))
  let Z:=fun A:Set Ω=>(G ∩ A) ×ˢ (Set.univ:Set (Vec k))
  have z(A:Set Ω):P.real (Z A)=μ.real (G∩A):=by simp [P,Z,Measure.real]
  have one:F (t+d)⊆Z {x|∀j,t<X x j}∪B:=by
    intro y hy
    by_cases w:y∈B
    · exact Or.inr w
    refine Or.inl ⟨⟨hy.1.1,fun j=>?_⟩,mem_univ _⟩
    have q:t+d ≤ X y.1 j+√(v:ℝ)*y.2 j:=hy.2 j
    linarith [(abs_lt.mp (g y w j)).2]
  have two:Z {x|∀j,t≤X x j}⊆F (t-d)∪B:=by
    intro y hy
    by_cases w:y∈B
    · exact Or.inr w
    refine Or.inl ⟨⟨hy.1.1,hy.2⟩,fun j=>?_⟩
    change t-d≤ X y.1 j+√(v:ℝ)*y.2 j
    linarith [(abs_lt.mp (g y w j)).1,show t≤X y.1 j from hy.1.2 j]
  rw [←z,←z,sub_le_iff_le_add]
  exact ⟨(measureReal_mono one).trans ((measureReal_union_le ..).trans (add_le_add le_rfl e)),
    (measureReal_mono two).trans ((measureReal_union_le ..).trans (add_le_add le_rfl e))⟩

theorem blur_eq (μ:Measure Ω) [IsProbabilityMeasure μ]
    {G:Set Ω} (gm:MeasurableSet G) {X:Ω→Vec k} (xm:Measurable X)
    {v:ℝ≥0} (vp:v≠0) (q:Vec k) :
    (∫y in orthant q,smDens μ (G.indicator fun _=>1) X v y) = blurred μ G X v q := by
  let N:=jitterLaw k 1
  letI:IsProbabilityMeasure N:=inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _:Fin k=>gaussianReal 0 1))
  have am:=orthant_measurable q
  have e:MeasurableSet ((G ×ˢ Set.univ) ∩ perturbed X v (orthant q)):=
    (gm.prod MeasurableSet.univ).inter
      (((xm.comp measurable_fst).add (measurable_snd.const_smul (√(v:ℝ)))) am)
  rw [smooth_set_eq _ _ (measurable_const.indicator gm) ((integrable_const _).indicator gm)
    _ xm vp am]
  unfold blurred Measure.real
  rw [Measure.prod_apply e,←integral_toReal (measurable_measure_prodMk_left
    (ν:=N) e).aemeasurable (Eventually.of_forall fun _=>measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun x=>?_ )
  dsimp only
  by_cases l:x∈G
  · have ep:Prod.mk x ⁻¹' ((G ×ˢ Set.univ) ∩ perturbed X v (orthant q)) =
        {y|X x+√(v:ℝ) • y ∈ orthant q}:=by ext y;simp [l,perturbed]
    rw [Set.indicator_of_mem l,one_mul,ep];rfl
  · have ep:Prod.mk x ⁻¹' ((G ×ˢ Set.univ) ∩ perturbed X v (orthant q)) =
        ∅:=by ext y;simp [l]
    rw [Set.indicator_of_not_mem l,zero_mul,ep,measure_empty,ENNReal.toReal_zero]


end OrdinaryWildThreeHalves.EvenFit.Signed
