import EmpiricalScalarGap
import EmpiricalScalarIdentity
import EmpiricalStandardClass
import EmpiricalSharpParameters
open Real MeasureTheory Filter Set
open scoped BigOperators Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalSharpClass
open Experiments Specification EmpiricalEndpoint EmpiricalRankEvents FractionalClass
def Family (q:ℝ): Set (RowLaw 1):=
 {Q|∃ A r:ℝ,∃h0:0≤r,∃h1:r≤1,1≤A ∧ r≤1/2 ∧ r*A^q≤1 ∧ Q=stdRow 1 r A h0 h1}

private theorem at_degree (d:ℕ)(dp:0<d){q:ℝ}(hq:2<q):
 ∃ b:ℝ,0<b ∧ ∀Q∈Family q,liftGap Q d b (3/4):=by
 obtain ⟨b,bp,g⟩:=EmpiricalScalarGap.common d dp
 refine ⟨b/(1/2:ℝ)^d,by positivity,?_⟩
 rintro _ ⟨A,r,r0,r1,a1,rh,ra,rfl⟩
 let P:=EmpiricalMixtureLower.P A r r1
 have h:=EmpiricalScalarIdentity.projection A r r0 r1
 have e:=EmpiricalStandardClass.scale_eq P r0 r1 h
 have hh:=EmpiricalStandardClass.admissible hq a1 r0 r1 ra
 rw [←e]
 exact liftGap_scale P _ (by norm_num) (by norm_num) (fun _=>hh.2.2.2) (g P r A r0 rh h)

theorem common {q:ℝ}(hq:2<q):
 ∃b:ℝ,0<b ∧ ∀Q∈Family q,standardRows Q ∧
 momentBound Q q ((2:ℝ)^q*(SharpArbitraryMarks.gaussianAbsolute q+1)) ∧
 SharpArbitraryMarks.hasSmoothSymmetricMarginals Q ∧
 ∀d:ℕ,d∈({2,3,4}:Finset ℕ)→liftGap Q d b (3/4):=by
 obtain ⟨b₂,h₂,g₂⟩:=at_degree 2 (by decide) hq
 obtain ⟨b₃,h₃,g₃⟩:=at_degree 3 (by decide) hq
 obtain ⟨b₄,h₄,g₄⟩:=at_degree 4 (by decide) hq
 let B:=b₂+b₃+b₄
 refine ⟨B,by dsimp [B];positivity,?_⟩
 intro Q Qm
 obtain ⟨A,r,r0,r1,a1,rh,ra,e⟩:=id Qm
 have k:=EmpiricalStandardClass.admissible hq a1 r0 r1 ra
 refine ⟨e ▸ k.1,e ▸ k.2.1,e ▸ k.2.2.1,?_⟩
 intro d hd t hi
 simp only [Finset.mem_insert,Finset.mem_singleton] at hd
 rcases hd with h|h|h
 · subst d;apply g₂ Q ⟨A,r,r0,r1,a1,rh,ra,e⟩ t;apply le_trans _ hi;apply pow_le_pow_left₀ h₂.le _ 2;dsimp [B];linarith
 · subst d;apply g₃ Q ⟨A,r,r0,r1,a1,rh,ra,e⟩ t;apply le_trans _ hi;apply pow_le_pow_left₀ h₃.le _ 2;dsimp [B];linarith
 · subst d;apply g₄ Q ⟨A,r,r0,r1,a1,rh,ra,e⟩ t;apply le_trans _ hi;apply pow_le_pow_left₀ h₄.le _ 2;dsimp [B];linarith
end SelfNormalized.EmpiricalSharpClass
