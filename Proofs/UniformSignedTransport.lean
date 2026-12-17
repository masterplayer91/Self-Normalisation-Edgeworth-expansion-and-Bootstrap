import JointSignedGaussian
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder

/-- Uniform perturbation of the actual Gaussian Edgeworth law in *all*
covariances, all cutoff locations, and the full scaled third-moment tensor.
The size of the tensor is paid quadratically, so only fourth moments are
needed to control its contribution. -/
theorem uniform_signed_transport (p:ℕ){κ K B:ℝ}(kp:0<κ)(Kp:0<K):
  ∃δ C:ℝ,0<δ ∧ 0≤C ∧ ∀(A D:M (p+1))(z:ℝ)(t v:Vec (p+1))(m m₀:Tensor3 (p+1))(H:Entries (p+1)),
    let R:Entries (p+1):=gram A;let Q:Entries (p+1):=gram D
    let d:SignedState (p+1):=((Q-R,t-(fun _=>z)),m)
    let d₀:SignedState (p+1):=((H,v),m₀)
    ‖(R,z)‖≤B → spectrum (gram A) κ K → spectrum (gram D) κ K → ‖d‖≤δ →
    (∀i j,H i j=H j i) →
    |signedCorner D t m-diagonalCdf A false z-
      ((locDrift A z v+covBoundary A (Matrix.of H) z)+
      (∑i,∑j,∑k,m₀ i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0)/6)|≤
      C*(‖d‖^2+‖d-d₀‖):=by
  let S:=signedOrigin '' massClass (p+1) κ K B
  have cm:Continuous (signedOrigin (p:=p+1)):=by unfold signedOrigin diagonalEmbed;fun_prop
  have kc:IsCompact S:=(massClass_compact (p+1) κ K B).image cm
  have sf(s:SignedState (p+1))(hs:s∈S):ContDiffAt ℝ 2 signedField s:=by
    obtain ⟨⟨R,z⟩,⟨_,sy,sp⟩,rfl⟩:=hs
    let A:=factorOf (Matrix.of R)
    have g:=gram_factorOf (Matrix.of R) (ps_of_spectrum _ (Matrix.ext (fun i j=>sy j i)) kp.le sp)
    have e:gram A=Matrix.of R:=g
    have m:= (signed_field_law A (fun _=>z) 0 kp Kp (e ▸ sp) 2).1
    rw [e] at m;exact m
  obtain ⟨δ,C,dp,cp,base⟩:=compact_taylor _ _ kc sf
  refine ⟨δ,C,dp,cp,?_⟩
  intro A D z t v m m₀ H R Q d d₀ nb sa sd small sy
  let s:=signedOrigin (R,z)
  let L:=fderiv ℝ signedField s
  have ins:s∈S:=⟨(R,z),⟨nb,sym_gram A,sa⟩,rfl⟩
  have h:=(base s ins).2 d small
  have op:= (L.le_opNorm (d-d₀)).trans (mul_le_mul_of_nonneg_right (base s ins).1 (norm_nonneg _))
  have a:s+d=((Q,t),m):=by ext <;> simp [s,signedOrigin,diagonalEmbed,d]
  have law:signedField s=diagonalCdf A false z:=by
    have f:=(signed_field_law A (fun _=>z) 0 kp Kp sa 2).2
    have cf:=threshold_as_box A z 0
    simpa [s,R,signedOrigin,diagonalEmbed,signedCorner] using f.trans (by simpa [signedCorner] using cf.symm)
  have mod:=signed_gradient A z H v m₀ sy kp Kp sa
  change L d₀=_ at mod
  rw [a,(signed_field_law D t m kp Kp sd 2).2,law] at h
  rw [map_sub] at op
  change |signedCorner D t m-diagonalCdf A false z-L d|≤C*‖d‖^2 at h
  change |L d-L d₀|≤C*‖d-d₀‖ at op
  rw [←mod]
  calc
    _=|(signedCorner D t m-diagonalCdf A false z-L d)+(L d-L d₀)|:=by ring_nf
    _≤ _:= (abs_add_le ..).trans ((add_le_add h op).trans_eq (by ring))
#print axioms uniform_signed_transport
end SelfNormalized.EmpiricalPrice
