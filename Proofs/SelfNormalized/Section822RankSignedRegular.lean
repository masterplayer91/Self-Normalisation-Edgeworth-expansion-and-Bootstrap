import SelfNormalized.Section822RankSignedKeep
import SelfNormalized.Section822RankSignedKernel

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



open Section811.Bridge
variable {a:ℝ}

def signedGood (P:ProbabilityMeasure (Vec p)) (M κ B a b R₀ Q₀ R Q:ℝ)
    (x:Rows n p) (w:Vec n):Prop:=
  regular M κ B a R₀ Q₀ P x ∧ keepColumns a x=Finset.univ ∧
  regular (M+B^4*M) (κ/4) B b R Q P (resample x w) ∧
  keepColumns b (resample x w)=Finset.univ

theorem signed_regular (N:ℕ) (wt:weightClass ν B) (kp:0<κ)
    (mn:0≤M) (bp:0<b) (bu:b≤1/2) (ap:0<a) (ab:a≤b) (scale:a*(B+1)≤b/4):
    ∃ D δ R₀ Q₀ R Q:ℝ,0<D ∧ 0<δ ∧ 0<R₀ ∧ 0<Q₀ ∧ 0<R ∧ 0<Q ∧
    ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → p≤N → rate n p≤δ →
    ((sample P n).prod (sample ν n)).real
      {z|¬signedGood P M κ B a b R₀ Q₀ R Q z.1 z.2}≤D*(logSize n p^3/n):=by
  obtain ⟨v,hv⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg v).trans hv
  have bt:b≤1:=by linarith
  have at₀:=ab.trans bt
  let J:=deletionConstant ((Drop.stretch a B)^4*M) a
  have jn:0≤J:=by unfold J deletionConstant;positivity
  obtain ⟨R₀,S₀,δ,rp₀,sp₀,dp,du,ex⟩:=band_exception (M:=M) (K:=U) kp ap at₀ bn (le_refl 0)
  obtain ⟨Q₀,qp₀,init⟩:=good_mid (κ:=κ) (K:=U) mn ap at₀
  obtain ⟨Q,qp,middle⟩:=both_good_mid (κ:=κ) (K:=U) wt mn bp bt ap scale
  obtain ⟨R,rp,bd⟩:=refit_band (U:=U) wt mn kp bp bt ap at₀ scale
    (show B^4*M≤M+B^4*M from le_add_of_nonneg_left mn)
  obtain ⟨S,sp,band⟩:=bd R le_rfl
  refine ⟨(S₀+6)+(S+12)+N*J,δ,R₀,Q₀,R,Q,by positivity,dp,rp₀,qp₀,rp,qp,?_⟩
  intro n p _ _ P data dim sm
  have ru:=sm.trans du
  let μ:=(sample P n).prod (sample ν n)
  let G:={x:Rows n p|¬regular M κ B a R₀ Q₀ P x}
  have h:μ.real (G ×ˢ (Set.univ:Set (Vec n)))≤(S₀+6)*(logSize n p^3/n):=by
    unfold μ
    rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one,←rate_squared,add_mul]
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      (add_le_add (ex n p P data sm) (init n p P data ru)))
    intro x hx
    by_cases h:x∈originalLinearBandBad M κ B a R₀ 0
    · exact Or.inl h
    exact Or.inr (fun g=>hx ⟨h,g⟩)
  have refit:=joined_regular bp sp (band n p P data) (middle n p P data)
  have keep:=all_kept wt data mn ap ab bu ru
  have k:=keep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dim) jn) (sq_nonneg _))
  rw [rate_squared] at k
  rw [add_mul,add_mul (S₀+6)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add h refit)) k))
  rintro ⟨x,w⟩ hx
  by_cases a0:regular M κ B a R₀ Q₀ P x
  swap
  · exact Or.inl (Or.inl ⟨a0,Set.mem_univ _⟩)
  by_cases cols:keepColumns a x=Finset.univ ∧ keepColumns b (resample x w)=Finset.univ
  swap
  · exact Or.inr cols
  left;right
  have eq:bandProxy a b x w=resample x w:=by
    funext i j
    exact proxy_eq b w (by rw [cols.1];simp) i
  intro y
  change regular _ _ _ _ _ _ _ (bandProxy a b x w) at y
  rw [eq] at y
  exact hx ⟨a0,cols.1,y,cols.2⟩

end OrdinaryWildThreeHalves.EvenFit.One
