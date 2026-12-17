import SelfNormalized.Section822Linear
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}
variable {v:ℝ}

def Universal :=
  ∀{M κ U L b ρ u W:ℝ}, 0≤M → 0<κ → 0<U → 0≤L → 0<b → 0≤ρ → ρ<1 →
     0<u → 1≤W → Usable M κ U L b ρ u W

theorem linear_bound (h:Parameters ν B η β M κ U b ρ) (uniform:Universal) :
    Moving.linearBound M κ U b ρ η := by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  have eu:=h.eta_lt
  have mn:=h.moment
  obtain ⟨_,l,_,lp,ctrl⟩:=shift_transfer h
  let W₀:=priceConst κ U η
  let G:=(W₀/l)^2
  have gn:0≤G:=sq_nonneg _
  obtain ⟨d,u,W,dp,up',w1,cent⟩:=center_range (κ:=κ) (M:=M) up ep eu
  obtain ⟨c,z,δ,cp,cu,zn,δp,bud⟩:=
    uniform mn h.lower up (mul_nonneg mn gn) h.freq_pos h.gap_lo h.gap_hi up' w1
  obtain ⟨D,dn,drop⟩:=observed_central_deletion_full (κ:=κ) mn cp cu up (by positivity:0<η/4)
  let K:=M*G/c^2+M*G/(d/2)^2+D+D+sieveCost 5 U η z
  refine ⟨max K (1/δ^2),5,lt_of_lt_of_le (by positivity:0<1/δ^2) (le_max_right ..),by norm_num,?_⟩
  intro n p _ _ P F data fac s tc
  rw [←rate_squared]
  by_cases sm:rate n p≤δ
  · have orig:=Move.design data
    obtain ⟨ds,t₀,sl,su⟩:=cent n p P F orig fac s tc
    let v:=fun _:Rows n p=>s-d/rootDim p
    have e₁:=drop n p P F orig fac v v (fun _=>⟨t₀,t₀⟩)
    have e₂:=drop n p (law (negs p) P) F (rotated _ P orig)
      (fun i j=>(fac i j).trans (neg_corr P i j).symm) v v (fun _=>⟨t₀,t₀⟩)
    have ds':=mul_le_mul_of_nonneg_left (min_le_right 1 (rate n p^2)) dn
    let H:=priceTable n P F univ s
    have q:=(ctrl n p P F (data.restrict (by norm_num)) fac s tc).1
    have t':curve F s∈Icc (η/2) (1-η/2):=
      ⟨by linarith only [ep,tc.1],by linarith only [ep,tc.2]⟩
    have pm:gramMass H≤W₀*logSize 1 p:=price_norm orig h.lower up F fac ep eu t' n
    exact (recover orig fac h.lower up gn mn data.gap h.freq_pos h.gap_lo h.gap_hi
      (shifted_mass pm lp q) cp dp ds zn ep tc (bud n p sm s sl su)
      (e₁.trans ds') (e₂.trans ds')).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  · have p0:0≤Moving.linearCDF n P F s:=measureReal_nonneg
    have p1:Moving.linearCDF n P F s≤1:=measureReal_le_one
    have low:δ^2≤rate n p^2:=pow_le_pow_left₀ δp.le (not_le.mp sm).le _
    have bnd:1≤1/δ^2*rate n p^2:=by
      rw [div_mul_eq_mul_div,one_mul]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa)
    exact le_trans (b:=1) (abs_le.mpr ⟨by linarith only [p0,tc.2,ep],by linarith only [p1,tc.1,ep]⟩)
      (bnd.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))

end OrdinaryWildThreeHalves.EvenFit.Signed
