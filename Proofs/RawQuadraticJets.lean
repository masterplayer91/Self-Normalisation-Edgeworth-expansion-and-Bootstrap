import DirectionWord
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Real Finset
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open EmpiricalCalibration
variable {E:Type*} [NormedAddCommGroup E][NormedSpace ℝ E]

private abbrev Atom (E:Type*):=ℕ × ℕ × List E
private def grow (u v:E)(a:Atom E):List (Atom E):=
  [(a.1*a.2.1,a.2.1-1,a.2.2),(a.1,a.2.1,u::a.2.2),(2*a.1,a.2.1+1,v::a.2.2)]
private def table (u v:E):ℕ→List (Atom E)
  | 0=>[(1,0,[])]
  | n+1=>(table u v n).flatMap (grow u v)
private theorem depth(u v:E)(n:ℕ)(a:Atom E)(ah:a∈table u v n):a.2.2.length≤n:=by
  induction n generalizing a with
  | zero=>simp [table] at ah;subst a;simp
  | succ n ih=>
    obtain ⟨b,bh,ab⟩:=List.mem_flatMap.mp ah
    obtain h:=ih b bh;simp only [grow,List.mem_cons,List.not_mem_nil,or_false] at ab
    rcases ab with rfl|rfl|rfl <;> simp_all <;> omega

def quadraticLine (z u v:E)(t:ℝ):E:=z+t•u+t^2•v
private def readAtom(f:E→ℝ)(z u v:E)(a:Atom E)(t:ℝ):ℝ:=(a.1:ℝ)*t^a.2.1*wordD a.2.2 f (quadraticLine z u v t)
private theorem read_derivative {n:ℕ}{f:E→ℝ}(sf:ContDiff ℝ (n+1:ℕ) f)(z u v:E)(a:Atom E)(ah:a.2.2.length≤n)(t:ℝ):
    HasDerivAt (readAtom f z u v a) (((grow u v a).map (fun b=>readAtom f z u v b t)).sum) t:=by
  let w:=a.2.2;let k:=a.2.1;let c:ℝ:=a.1;let y:=quadraticLine z u v t
  have sw:ContDiff ℝ 1 (wordD w f):=word_smooth w (sf.of_le (by exact_mod_cast (show 1+w.length≤n+1 by dsimp [w];omega)))
  have dp:HasDerivAt (fun t:ℝ=>t^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
  have path:HasDerivAt (quadraticLine z u v) (u+(2*t)•v) t:=by
    simpa only [quadraticLine,one_smul,id_eq] using (((hasDerivAt_id t).smul_const u).const_add z).add (dp.smul_const v)
  have df:HasDerivAt (fun t=>wordD w f (quadraticLine z u v t)) (fderiv ℝ (wordD w f) y (u+(2*t)•v)) t:=
    (sw.differentiable (by decide) y).hasFDerivAt.comp_hasDerivAt _ path
  have prod:=((hasDerivAt_pow k t).const_mul c).mul df
  convert prod using 1
  simp [grow,readAtom,wordD,ddir,k,c,w,y,map_add,map_smul,pow_succ] <;> ring

private theorem table_deriv {n:ℕ}{f:E→ℝ}(sf:ContDiff ℝ (n+1:ℕ) f)(z u v:E)(t:ℝ):
    HasDerivAt (fun t=>((table u v n).map (fun b=>readAtom f z u v b t)).sum)
      (((table u v (n+1)).map (fun b=>readAtom f z u v b t)).sum) t:=by
  have g(L:List (Atom E))(h:∀a∈L,a.2.2.length≤n):
      HasDerivAt (fun t=>(L.map (fun b=>readAtom f z u v b t)).sum)
        (((L.flatMap (grow u v)).map (fun b=>readAtom f z u v b t)).sum) t:=by
    induction L with
    | nil=>simpa using hasDerivAt_const t (0:ℝ)
    | cons a L ih=>
      simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append] using
        (read_derivative sf z u v a (h a (by simp)) t).add (ih (fun b bh=>h b (by simp [bh])))
  exact g _ (depth u v n)

private theorem jet_table {n:ℕ}{f:E→ℝ}(sf:ContDiff ℝ n f)(z u v:E)(t:ℝ):
    iteratedDeriv n (fun t=>f (quadraticLine z u v t)) t=((table u v n).map (fun b=>readAtom f z u v b t)).sum:=by
  induction n generalizing t with
  | zero=>simp [table,readAtom,wordD]
  | succ n ih=>
    have h:=funext (ih (sf.of_le (by exact_mod_cast Nat.le_succ n)))
    rw [iteratedDeriv_succ,h,(table_deriv sf z u v t).deriv]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1100000 in
theorem quadratic_cubic_exact {f:E→ℝ}(sf:ContDiff ℝ 3 f)(z u v:E):
    iteratedDeriv 3 (fun t=>f (quadraticLine z u v t)) 0/6 =
        wordD [u,u,u] f z/6+(wordD [u,v] f z+wordD [v,u] f z)/2:=by
  have e:=congrFun (dir_dir_comm u v (sf.of_le (by decide))) z
  change wordD [u,v] f z=wordD [v,u] f z at e
  rw [jet_table sf];simp [table,grow,readAtom,quadraticLine,e];ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem quadratic_quartic_exact {f:E→ℝ}(sf:ContDiff ℝ 4 f)(z u v:E):
    iteratedDeriv 4 (fun t=>f (quadraticLine z u v t)) 0/24 =
        wordD [u,u,u,u] f z/24+(wordD [u,u,v] f z+wordD [u,v,u] f z+wordD [v,u,u] f z)/6+wordD [v,v] f z/2:=by
  have a:wordD [u,u,v] f=wordD [u,v,u] f:=by
    change ddir u (ddir u (ddir v f))=ddir u (ddir v (ddir u f))
    rw [dir_dir_comm u v (sf.of_le (by decide))]
  have b:=dir_dir_comm u v (dir_smooth u (sf.of_le (by decide:((2+1:ℕ):WithTop ℕ∞)≤4)))
  change wordD [u,v,u] f=wordD [v,u,u] f at b
  rw [jet_table sf];simp [table,grow,readAtom,quadraticLine,a,b];ring

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.quadratic_quartic_exact
