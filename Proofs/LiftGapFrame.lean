import EmpiricalCenterShear
open MeasureTheory Real Set Finset MvPolynomial
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments Specification PolynomialBandShift EmpiricalFrequency PolynomialJitter
variable {p d k:ℕ}
private theorem sum_deg (s:E p):deg s=∑j,s j:=Finsupp.sum_fintype _ _ (fun _=>rfl)
def powers (F:Frame p k d)(i:Fin k)(j:Fin p):Fin (d+1):=
  ⟨F.ex i j,Nat.lt_succ_of_le ((single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ j)).trans ((sum_deg _).symm.trans_le (F.bound i)))⟩
theorem power_in (F:Frame p k d)(i:Fin k):powers F i∈liftIndices p d:=by
  classical
  unfold liftIndices
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change 1≤(∑j,F.ex i j) ∧ (∑j,F.ex i j)≤d
  rw [←sum_deg]
  refine ⟨?_,F.bound i⟩
  by_contra! q
  have h:deg (F.ex i)=0:=by omega
  apply F.pos i;ext j
  apply Nat.eq_zero_of_le_zero
  apply (single_le_sum (s:=univ) (f:=fun m=>F.ex i m) (fun _ _=>Nat.zero_le _) (mem_univ j)).trans
  rw [←sum_deg,h]

def EIndex(F:Frame p k d):Fin k ≃ (↑(liftIndices p d) : Type _):=
  Equiv.ofBijective (fun i=>⟨powers F i,power_in F i⟩) (by
    constructor
    · intro i j h;apply F.inj;ext z
      exact congrArg Fin.val (congrFun (congrArg Subtype.val h) z)
    · rintro ⟨a,ha⟩
      have b:=((mem_filter.mp ha).2)
      let e:E p:=Finsupp.equivFunOnFinite.symm (fun j=>(a j:ℕ))
      have ef(j:Fin p):e j=(a j:ℕ):=congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j=>(a j:ℕ))) j
      have de:deg e=∑j,(a j:ℕ):=by simp_rw [sum_deg,ef]
      have nz:e≠0:=by
        intro h;rw [h] at de;have z:(∑j,(a j:ℕ))=0:=de.symm;omega
      obtain ⟨i,eq⟩:=F.complete e nz (de.trans_le b.2)
      refine ⟨i,Subtype.ext (funext (fun j=>Fin.ext ?_))⟩
      change F.ex i j=(a j:ℕ);rw [eq,ef])

private theorem pow_features(F:Frame p k d)(i:Fin k)(x:V p):features F i x=∏j,(x j)^(powers F i j:ℕ):=by
  rw [features,eval_monomial,one_mul];exact Finsupp.prod_fintype _ _ (fun j=>pow_zero _)

/-- The manuscript's finite multi-index Cramér condition implies the required
Fourier gap for *every* enumeration of the same nonconstant monomials. -/
theorem liftGap_frame(F:Frame p k d)(P:RowLaw p){b ρ:ℝ}(bp:0≤b)(gap:liftGap P d b ρ)
    (v:V k)(hv:b≤‖v‖):‖cf F (P:Measure (V p)) v‖≤ρ:=by
  let E:=EIndex F
  let t:=fun z:(Fin p→Fin (d+1))=>if hz:z∈liftIndices p d then v (E.symm ⟨z,hz⟩) else 0
  have tE(i:Fin k):t (E i).val=v i:=by simp [t]
  have sumEq (f:(Fin p→Fin (d+1))→ℝ):(∑z∈liftIndices p d,f z)=∑i:Fin k,f (E i).val:=by
    rw [←Finset.sum_attach]; exact (E.sum_comp (fun z=>f z.val)).symm
  have large:b^2≤∑z∈liftIndices p d,(t z)^2:=by
    rw [sumEq];simp_rw [tE]
    have bd:‖v‖≤sqrt (∑i,(v i)^2):=by
      apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2
      intro j;rw [Real.norm_eq_abs]
      have sq:=(single_le_sum (s:=univ) (f:=fun i=>(v i)^2) (fun i _=>sq_nonneg _) (mem_univ j))
      simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt sq
    have h:=pow_le_pow_left₀ bp (hv.trans bd) 2
    rwa [sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)] at h
  have phEq (x:V p):ph F v x=
        Complex.exp (Complex.I*((∑z∈liftIndices p d,t z*∏j,(x j)^(z j:ℕ)):ℝ)):=by
    rw [sumEq];simp_rw [tE];rw [mul_comm Complex.I]
    unfold ph liftedPhase;congr 3
    apply sum_congr rfl;intro i _
    rw [pow_features];rfl
  unfold cf;simp_rw [phEq];exact gap t large

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.liftGap_frame
