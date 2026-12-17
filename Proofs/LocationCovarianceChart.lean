import CovarianceTaylor
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder
open GaussianOrthant (bil covariance_precision_bounds)

def varMark {p:ℕ}(w:List (Fin p))(s:Entries p×Vec p):ℝ:=
   jetMark (shiftedEvent (lowerShape p)) w (CubeDensityChart.invEntries s.1,s.2)

theorem translate_word {p}(A:M p)(z:Vec p)(w:List (Fin p))(u:Vec p):
    ddWord (factorBox A (fun j=>Iic (z j))) w u=ddWord (factorBox A (fun _=>Iic 0)) w (u-z):=by
  induction w generalizing u with
  | nil=>
    unfold ddWord factorBox;congr 1;ext x;apply forall_congr';intro j
    change _+u j≤z j ↔ _+(u j-z j)≤0;constructor <;> intro h <;> linarith
  | cons j w ih=>
    have eq(t:ℝ):perturb u j t-z=perturb (u-z) j t:=by
      ext i;by_cases e:i=j
      · subst i;simp [perturb];ring
      · simp [perturb,e]
    change deriv _ 0=deriv _ 0
    simp_rw [ih,eq]

theorem var_mark_law {p}(A:M p)(z:Vec p)(w:List (Fin p)){κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(r:ℕ):
    ContDiffAt ℝ r (varMark w) (gram A,z) ∧
    varMark w (gram A,z)=ddWord (factorBox A (fun j=>Iic (z j))) w 0:=by
  obtain ⟨iv,_,lo,_⟩:=covariance_precision_bounds (gram A) (sym_gram A) kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  have det:(gram A).det≠0:=by have eq:=congrArg Matrix.det iv;simp only [Matrix.det_mul,Matrix.det_one] at eq;intro e;rw [e,mul_zero] at eq;exact zero_ne_one eq
  let s:Entries p×Vec p:=(gram A,z)
  have c:ContDiffAt ℝ r (fun v:Entries p×Vec p=>(CubeDensityChart.invEntries v.1,v.2)) s:=
    ((CubeDensityChart.inv_smooth r det).comp s contDiffAt_fst).prodMk contDiffAt_snd
  have m:=true_spatial_marks A kp Kp sp 0 w (-z) r
  simp only [Pi.neg_apply,zero_sub,neg_neg] at m
  refine ⟨ContDiffAt.comp (g:=jetMark _ w) (f:=fun v:Entries p×Vec p=>(CubeDensityChart.invEntries v.1,v.2)) s m.1 c,?_⟩
  rw [translate_word A z w 0,zero_sub];exact m.2

def diagonalEmbed {p:ℕ}(s:Entries p×ℝ):Entries p×Vec p:=(s.1,fun _=>s.2)

theorem var_mark_taylor {p}(w:List (Fin p)){κ K B:ℝ}(kp:0<κ)(Kp:0<K):
  ∃δ C:ℝ,0<δ ∧ 0≤C ∧ ∀(A:M p)(z:ℝ),‖((fun i j:Fin p=>gram A i j),z)‖≤B → spectrum (gram A) κ K →
    let s:=diagonalEmbed (gram A,z)
    ‖fderiv ℝ (varMark w) s‖≤C ∧
    ∀e:Entries p×Vec p,‖e‖≤δ→‖varMark w (s+e)-varMark w s-(fderiv ℝ (varMark w) s) e‖≤C*‖e‖^2:=by
  let S:=diagonalEmbed '' massClass p κ K B
  have cm:Continuous (diagonalEmbed (p:=p)):=by unfold diagonalEmbed;fun_prop
  have kc:IsCompact S:=(massClass_compact p κ K B).image cm
  have sf(s:Entries p×Vec p)(hs:s∈S):ContDiffAt ℝ 2 (varMark w) s:=by
    obtain ⟨⟨R,z⟩,⟨_,sy,sp⟩,rfl⟩:=hs
    let A:=factorOf (Matrix.of R)
    have g:=gram_factorOf (Matrix.of R) (ps_of_spectrum _ (Matrix.ext (fun i j=>sy j i)) kp.le sp)
    have e:gram A=Matrix.of R:=g
    have m:= (var_mark_law A (fun _=>z) w kp Kp (e ▸ sp) 2).1
    rw [e] at m;exact m
  obtain ⟨d,C,dp,cp,base⟩:=compact_taylor _ _ kc sf
  exact ⟨d,C,dp,cp,fun A z nb sp=>base _ ⟨(gram A,z),⟨nb,sym_gram A,sp⟩,rfl⟩⟩
#print axioms var_mark_taylor
end SelfNormalized.EmpiricalPrice
