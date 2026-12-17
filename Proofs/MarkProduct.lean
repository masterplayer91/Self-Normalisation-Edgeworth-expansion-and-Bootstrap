import SourceSymbol

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.OperatorCylinder
open ProjectionDisk

/-- The convolution of the physical curvature coefficient with the affine
exponential, with no extra binomial multiplicity. -/
theorem deriv_exp_convolution (f:ℂ→ℂ) {r:ℝ≥0} (hr:0<r)
    (hol:DifferentiableOn ℂ f (closedBall 0 r)) (a:ℂ) (d:ℕ) :
    iteratedDeriv d (fun z:ℂ=>f z*Complex.exp (a*z)) 0 =
      ∑ j∈Finset.range (d+1),diskCoeff f r j * (d.descFactorial j:ℂ) * a^(d-j) := by
  let C := fun n=>∑ j∈Finset.range (n+1), diskCoeff f r j * (a^(n-j)/(n-j).factorial)
  let F := fun z:ℂ=>f z*Complex.exp (a*z)
  have hF : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ C) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [hasFPowerSeriesAt_iff.mp ((hol.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt)] with z hz
    have ef : HasSum (fun j:ℕ=>z^j*diskCoeff f r j) (f z) := by
      simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,zero_add,
        diskCoeff, FormalMultilinearSeries.coeff,one_pow,one_mul] using hz
    have eg : HasSum (fun j:ℕ=>(a*z)^j/(j.factorial:ℂ)) (Complex.exp (a*z)) := by
      rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable ℂ _).hasSum
    have both := hasSum_sum_range_mul_of_summable_norm ef.summable.norm eg.summable.norm
    rw [ef.tsum_eq,eg.tsum_eq] at both
    simp only [F,zero_add]
    apply both.congr_fun
    intro n
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,FormalMultilinearSeries.coeff_ofScalars,
      smul_eq_mul,C,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have e : z^n=z^j*z^(n-j) := by rw [←pow_add];congr 1;have := Finset.mem_range.mp hj;omega
    rw [e,mul_pow]
    ring
  have uniq := hF.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hF
  have eq := congrArg (fun P:FormalMultilinearSeries ℂ ℂ ℂ=>P.coeff d) uniq
  simp only [FormalMultilinearSeries.coeff_ofScalars,F] at eq
  rw [div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero d)] at eq
  rw [eq,show C d = _ from rfl,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.factorial_mul_descFactorial (n:=d) (k:=j) (by have:=Finset.mem_range.mp hj;omega)
  have hh : ((d-j).factorial:ℂ)*(d.descFactorial j:ℂ) = (d.factorial:ℂ) := by exact_mod_cast h
  rw [←hh]
  field_simp [show ((d-j).factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero _] <;> ring

theorem finite_curvature_product {p} (γ:Fin p→ℕ) (f:Fin p→ℕ→ℂ)
    (vanish:∀ i j,γ i<j→f i j=0) {m:ℕ} (cap:∑ i,γ i≤m) :
    (∑ d∈Finset.range (m+1),∑ b:Sym (Fin p) d,∏ i,f i (b.val.count i)) =
      ∏ i, ∑ j∈Finset.range (γ i+1),f i j := by
  have vanish' (i:Fin p) (j:ℕ) (hj:j∉Finset.range (γ i+1)) : f i j=0 :=
    vanish i j (by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj)
  have hr (i:Fin p) := hasSum_sum_of_ne_finset_zero (s:=Finset.range (γ i+1)) (vanish' i)
  have H:= multiset_product_hasSum f _ hr (fun i=>(hr i).summable.norm)
  rw [←H.tsum_eq]
  symm
  apply tsum_eq_sum;intro d hd
  apply Finset.sum_eq_zero;intro b _
  have ex : ∃ i,γ i<b.val.count i := by
    by_contra! hall
    have card : (∑ i,b.val.count i)=d :=
      (Multiset.sum_count_eq_card (s:=Finset.univ) (fun _ _=>Finset.mem_univ _)).trans b.property
    exact hd (Finset.mem_range.mpr (by have:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hall i);omega))
  obtain ⟨i,hi⟩:=ex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (vanish i _ hi)

/-- The polynomial source cap exactly recovers every derivative of the
nonlinear square-root symbol of eligible order. -/
theorem mark_matches_exact {p} (c:Fin p→ℂ) (w:List (Fin p)) {δ:ℝ≥0}
    (hδ:0<δ) (h1:(δ:ℝ)<1) {m:ℕ} (cap:w.length≤m) :
    sourceMarkSum (fun src=>∏i,(src i-c i/2)^(w.count i)) m (curvatureMultiCoeff c δ) =
      orderedPartial (exactMark c) w 0 := by
  classical
  let f := fun i (z:ℂ)=>Complex.exp (-c i*sqrtCurvature z)
  let g := fun i (z:ℂ)=>f i z*Complex.exp ((-c i/2)*z)
  have fac : exactMark c = fun v=>∏ i,g i (v i) := by
    funext v
    rw [nonlinear_mark_factor]
    unfold affineMark curvatureGerm
    simp only [g,f,Finset.prod_mul_distrib,←Complex.exp_sum]
    rw [mul_comm]
    congr 1
    · congr 1
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    · congr 1
      rw [←Finset.sum_neg_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl;intro i _;ring
  have hol (i:Fin p):DifferentiableOn ℂ (f i) (closedBall 0 δ) := by
    intro z hz
    have zz:‖z‖<1 := (show ‖z‖≤(δ:ℝ) by simpa using hz).trans_lt h1
    exact ((sqrtCurvature_analytic zz).const_mul (-c i)).cexp.differentiableWithinAt
  rw [fac,separated_partial,marked_monomial_counts]
  let h := fun i j=>diskCoeff (f i) δ j*((w.count i).descFactorial j:ℂ)*(-c i/2)^(w.count i-j)
  have vanish (i:Fin p) (j:ℕ) (hj:w.count i<j) : h i j=0 := by simp [h,Nat.descFactorial_of_lt hj]
  have card : (∑ i,w.count i)=w.length :=
    by simpa only [Multiset.coe_count,Multiset.coe_card] using (Multiset.sum_count_eq_card (m:=(w:Multiset (Fin p))) (s:=Finset.univ) (fun _ _=>Finset.mem_univ _))
  calc
    _ = ∑ d∈Finset.range (m+1),∑ b:Sym (Fin p) d,∏ i,h i (b.val.count i) := by
      apply Finset.sum_congr rfl;intro d _
      apply Finset.sum_congr rfl;intro b _
      simp [h,f,curvatureMultiCoeff,Finset.prod_mul_distrib,mul_assoc]
    _ = _ := by
      rw [finite_curvature_product _ _ vanish (card.trans_le cap)]
      apply Finset.prod_congr rfl
      intro i _
      exact (deriv_exp_convolution (f i) hδ (hol i) (-c i/2) (w.count i)).symm
end SelfNormalized.OperatorCylinder
