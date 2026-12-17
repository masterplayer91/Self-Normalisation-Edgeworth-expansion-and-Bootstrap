import SelfNormalized.Section817ObservedDensity
import SelfNormalized.Section811Noise
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open Section811
variable {p k n:ℕ}

/- The elementary product Gaussian tail proof is the one used for the
one-sided sandwich in OrdinaryWildThreeHalves, specialized here to boxes. -/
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

private theorem jitter_exception {k : ℕ} (v : ℝ≥0) (vp : 0<(v:ℝ)) {d : ℝ} (dn : 0≤d) :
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


def draw (P:ProbabilityMeasure (Vec p)) (n:ℕ):= ((2:ℝ≥0∞)⁻¹) • bothRows P n

instance draw_prob (P:ProbabilityMeasure (Vec p)) (n:ℕ) : IsProbabilityMeasure (draw P n):=by
  have e (s : ℝ) : signedRows P n s Set.univ = 1 := by
    rw [signedRows,Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  constructor
  simp only [draw,Measure.smul_apply,bothRows,Measure.add_apply,e,smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

variable {Ω:Type*} [MeasurableSpace Ω]
def perturbed (X:Ω→Vec k) (v:ℝ≥0) (A:Set (Vec k)) : Set (Ω × Vec k) :=
  {z | X z.1 + √(v:ℝ) • z.2 ∈ A}

theorem jitter_mass (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) (s:ℝ)
    {R:Rows n p→ℝ} (rm:Measurable R) {v:ℝ≥0} (vp:v≠0) {A:Set (Vec k)} (am:MeasurableSet A):
    (∫ y in A,smoothed P J s v R y) =
      ((draw P n).prod (jitterLaw k 1)).real (perturbed (trial J s R) v A):=by
  have id:smoothed P J s v R=smDens (draw P n) (fun _=>1) (trial J s R) v:=by
    funext y
    simp only [smoothed,smDens,draw,one_mul,integral_smul_measure,ENNReal.toReal_inv,
      ENNReal.toReal_ofNat,smul_eq_mul,integral_const_mul,one_div]
  have fm:=trial_meas J s rm
  have e:MeasurableSet (perturbed (trial J s R) v A):=
    ((fm.comp measurable_fst).add (measurable_snd.const_smul (√(v:ℝ)))) am
  rw [id,smooth_set_eq _ _ measurable_const (integrable_const _) _ fm vp am]
  simp only [one_mul]
  unfold Measure.real
  letI:IsProbabilityMeasure (jitterLaw k 1):=inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  rw [Measure.prod_apply e,←integral_toReal (measurable_measure_prodMk_left
    (ν:=jitterLaw k 1) e).aemeasurable (Eventually.of_forall fun _=>measure_lt_top _ _)]
  rfl

def rangeBox (l u:Vec k) (d:ℝ):Set (Vec k) :=
  Set.Icc (fun j=>l j-d) (fun j=>u j+d)

def noiseCost (k:ℕ) (v:ℝ≥0) (d:ℝ) := k*2*exp (-d^2/(2*(v:ℝ)))

theorem box_sandwich (μ:Measure Ω) [IsProbabilityMeasure μ] (X:Ω→Vec k)
    (l u:Vec k) {v:ℝ≥0} (vp:v≠0) {d:ℝ} (dn:0≤d) (r:ℝ):
    let a:=fun q=>μ.real (X ⁻¹' rangeBox l u q)
    let b:=fun q=>(μ.prod (jitterLaw k 1)).real (perturbed X v (rangeBox l u q))
    a r≤b (r+d)+noiseCost k v d ∧ b r≤a (r+d)+noiseCost k v d := by
  intro a b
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
  have g(y:Ω×Vec k)(h:y∉B)(j:Fin k): |√(v:ℝ)*y.2 j|≤d:=by
    have f: |y.2 j| < d/√(v:ℝ):=lt_of_not_ge (fun hh=>h ⟨mem_univ _,j,hh⟩)
    rw [abs_mul,abs_of_pos sp,mul_comm]
    exact ((lt_div_iff₀ sp).mp f).le
  let Z:=fun q=>(X ⁻¹' rangeBox l u q) ×ˢ (Set.univ:Set (Vec k))
  have z(q):P.real (Z q)=a q:=by simp [P,Z,a,Measure.real]
  have outside {a b x z:ℝ} (t:a-r≤x) (w:x≤b+r) (p:|z|≤d):
      a-(r+d)≤x+z ∧ x+z≤b+(r+d):=by rw [abs_le] at p;constructor <;>linarith
  have inside {a b x z:ℝ} (t:a-r≤x+z) (w:x+z≤b+r) (p:|z|≤d):
      a-(r+d)≤x ∧ x≤b+(r+d):=by rw [abs_le] at p;constructor <;>linarith
  have one:Z r⊆perturbed X v (rangeBox l u (r+d))∪B:=by
    intro y hy
    by_cases c:y∈B
    · exact Or.inr c
    left
    obtain ⟨lo,hi⟩:=hy.1
    change X y.1+√(v:ℝ) • y.2∈Set.Icc _ _
    exact ⟨fun j=>(outside (lo j) (hi j) (g y c j)).1, fun j=>(outside (lo j) (hi j) (g y c j)).2⟩
  have two:perturbed X v (rangeBox l u r)⊆Z (r+d)∪B:=by
    intro y hy
    by_cases c:y∈B
    · exact Or.inr c
    refine Or.inl ⟨?_,mem_univ _⟩
    obtain ⟨lo,hi⟩:=hy
    exact ⟨fun j=>(inside (lo j) (hi j) (g y c j)).1, fun j=>(inside (lo j) (hi j) (g y c j)).2⟩
  rw [←z,←z]
  exact ⟨(measureReal_mono one).trans ((measureReal_union_le ..).trans (add_le_add le_rfl e)),
    (measureReal_mono two).trans ((measureReal_union_le ..).trans (add_le_add le_rfl e))⟩

end OrdinaryWildThreeHalves.EvenFit.Motion
