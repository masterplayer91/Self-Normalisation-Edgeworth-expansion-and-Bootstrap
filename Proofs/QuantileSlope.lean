import PriceTangent
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil covariance_precision_bounds)

theorem one_slope {p:ℕ}(A:M (p+1)){κ K:ℝ}(kp:0<κ)(Kp:0<K)
    (sp:spectrum (gram A) κ K)(L U:ℝ):∃c:ℝ,0<c ∧ ∀s∈Icc L U,∀t∈Icc L U,s≤t →
    c*(t-s)≤diagonalCdf A false t-diagonalCdf A false s:=by
  obtain ⟨inv,_,lo,hi⟩:=covariance_precision_bounds (gram A) (sym_gram A) kp Kp (fun z=>(sp z).1) (fun z=>(sp z).2)
  let B:=|L|+|U|+3
  let l:=K⁻¹;let u:=κ⁻¹
  have lp:0<l:=inv_pos.mpr Kp
  have up:0≤u:=(inv_pos.mpr kp).le
  have bn:0≤B:=by dsimp [B];positivity
  have bs:=slope_on_band p A (gram A)⁻¹ inv (B:=B) (L:=L) (U:=U) (v:=L-2) (w:=L-1) lp up bn lo hi false
    (by linarith) (by dsimp [B];linarith [neg_abs_le L,abs_nonneg U])
    (by dsimp [B];linarith [le_abs_self U,abs_nonneg L]) (by dsimp [B];linarith [neg_abs_le L,abs_nonneg U])
    (by dsimp [B];linarith [le_abs_self L,abs_nonneg U]) (fun z hz=>by simp;linarith [hz.2]) (by simp)
  exact ⟨_,mul_pos (floorDensity_pos _ lp) (pow_pos (by linarith) _),bs⟩

theorem strict_one_cdf {p:ℕ}(A:M (p+1)){κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K):
    StrictMono (diagonalCdf A false):=by
  intro s t st;obtain ⟨c,cp,h⟩:=one_slope A kp Kp sp s t
  have b:=h s ⟨le_rfl,st.le⟩ t ⟨st.le,le_rfl⟩ st.le
  linarith only [b,mul_pos cp (sub_pos.mpr st)]

theorem exact_own_level {F:ℝ→ℝ}(h:StrictMono F)(x:ℝ):Rank.lowerQuantile F (F x)=x:=
  le_antisymm (csInf_le (show BddBelow {t|F x≤F t} from ⟨x,fun _ ht=>h.le_iff_le.1 ht⟩)
    (show x∈{t|F x≤F t} from (le_refl (F x)))) (le_csInf ⟨x,show F x≤F x from le_rfl⟩ (fun _ ht=>h.le_iff_le.1 ht))

theorem threshold_as_box {p:ℕ}(A:M p)(z w:ℝ):
    diagonalCdf A false (z+w)=factorBox A (fun _=>Iic z) (fun _=>-w):=by
  rw [factorBox_asLaw _ _ (fun _=>measurableSet_Iic)]
  change (factorLaw A).real _=_
  congr 1;ext x;simp [testSet]

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.strict_one_cdf
