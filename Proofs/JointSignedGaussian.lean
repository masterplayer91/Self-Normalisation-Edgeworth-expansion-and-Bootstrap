import LocationPriceVariation
import EdgeQuarticChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder
abbrev SignedState (p:ℕ):=(Entries p×Vec p)×Tensor3 p
def cubicPart {p}(s:SignedState p):ℝ:=
  (∑i,∑j,∑k,s.2 i j k*varMark [i,j,k] s.1)/6
def signedField {p}(s:SignedState p):ℝ:=varMark [] s.1+cubicPart s
def signedCorner {p}(A:M p)(t:Vec p)(m:Tensor3 p):ℝ:=
  factorBox A (fun j=>Iic (t j)) 0+
   (∑i,∑j,∑k,m i j k*ddWord (factorBox A (fun j=>Iic (t j))) [i,j,k] 0)/6
def signedOrigin {p}(s:Entries p×ℝ):SignedState p:=(diagonalEmbed s,0)

theorem signed_field_law {p}(A:M p)(t:Vec p)(m:Tensor3 p){κ K:ℝ}
    (kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(r:ℕ):
    ContDiffAt ℝ r signedField ((gram A,t),m) ∧
      signedField ((gram A,t),m)=signedCorner A t m:=by
  have F(w:List (Fin p)):=var_mark_law A t w kp Kp sp r
  have cf(i j k:Fin p):ContDiffAt ℝ r (fun s:SignedState p=>s.2 i j k) ((gram A,t),m):=
    ((((contDiff_apply ℝ ℝ k).comp (contDiff_apply ℝ (Vec p) j)).comp (contDiff_apply ℝ (Entries p) i)).comp contDiff_snd).contDiffAt
  have cm(w:List (Fin p)):ContDiffAt ℝ r (fun s:SignedState p=>varMark w s.1) ((gram A,t),m):=
    ContDiffAt.comp (g:=varMark w) (f:=Prod.fst) ((gram A,t),m) (F w).1 contDiffAt_fst
  constructor
  · apply (cm []).add
    apply ContDiffAt.div_const
    apply ContDiffAt.sum;intro i _;apply ContDiffAt.sum;intro j _;apply ContDiffAt.sum;intro k _
    exact (cf i j k).mul (cm [i,j,k])
  · unfold signedField signedCorner cubicPart
    simp_rw [fun w=>(F w).2];rfl

theorem signed_gradient {p:ℕ}(A:M (p+1))(z:ℝ)(H:Entries (p+1))(v:Vec (p+1))(m:Tensor3 (p+1))
    (sy:∀i j,H i j=H j i){κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K):
   (fderiv ℝ signedField (signedOrigin (gram A,z))) ((H,v),m)=
      (locDrift A z v+covBoundary A (Matrix.of H) z)+
        (∑i,∑j,∑k,m i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0)/6:=by
  let s:=diagonalEmbed (gram A,z)
  let e:Entries (p+1)×Vec (p+1):=(H,v)
  let x:SignedState (p+1):=(s,0)
  let d:SignedState (p+1):=(e,m)
  have line:HasDerivAt (fun l:ℝ=>s+l • e) e 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add s
  have mark(w:List (Fin (p+1))):HasDerivAt (fun l:ℝ=>varMark w (s+l • e)) ((fderiv ℝ (varMark w) s) e) 0:=by
    have q:HasFDerivAt (varMark w) (fderiv ℝ (varMark w) s) (s+(0:ℝ) • e):=by
      simpa using ((var_mark_law A (fun _=>z) w kp Kp sp 1).1.differentiableAt le_rfl).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f:=fun l:ℝ=>s+l • e) (l:=varMark w) 0 q line
  have a(i j k:Fin (p+1)):HasDerivAt (fun l:ℝ=>(l*m i j k)*varMark [i,j,k] (s+l • e))
     (m i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0) 0:=by
    have w:=((hasDerivAt_id (0:ℝ)).mul_const (m i j k)).mul (mark [i,j,k])
    simp only [id_eq,one_mul,zero_mul,zero_add,add_zero,zero_smul] at w
    rw [←(var_mark_law A (fun _=>z) [i,j,k] kp Kp sp 1).2];exact w
  have full:HasDerivAt (fun l:ℝ=>signedField (x+l • d)) ((fderiv ℝ (varMark []) s) e+
      (∑i,∑j,∑k,m i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0)/6) 0:=by
    have w:= (mark []).add ((HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ) (fun j _=>HasDerivAt.sum (u:=Finset.univ) (fun k _=>a i j k)))).div_const 6)
    simpa [signedField,cubicPart,x,d,Pi.smul_apply,smul_eq_mul] using w
  have line':HasDerivAt (fun l:ℝ=>x+l • d) d 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have df:HasFDerivAt signedField (fderiv ℝ signedField x) (x+(0:ℝ) • d):=by
    simpa using ((signed_field_law A (fun _=>z) 0 kp Kp sp 1).1.differentiableAt le_rfl).hasFDerivAt
  have eq:=(HasFDerivAt.comp_hasDerivAt (l:=signedField) (f:=fun l:ℝ=>x+l • d) 0 df line').unique full
  rw [show (fderiv ℝ (varMark []) s) e=_ from price_vector_gradient A H sy z v kp Kp sp] at eq
  exact eq

#print axioms signed_gradient
end SelfNormalized.EmpiricalPrice
