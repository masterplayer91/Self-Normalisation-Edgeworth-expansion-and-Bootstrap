import FinalQuarticReduction
import PackedClassWidth
open MeasureTheory Real Finset Set
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeTensorMoments CubeDensityChart OrdinaryCLT EmpiricalCube EmpiricalRankEvents
open EmpiricalPrice (cubeParent)

abbrev Family0 (p:ℕ) := Entries p×ℝ→ℝ
abbrev Family4 (p:ℕ) := Entries p×ℝ→Tensor p 4
abbrev Family33 (p:ℕ) := Entries p×ℝ→Slots p 3→Slots p 3→ℝ

def familySymbol {p}(c:Family0 p)(k:Family4 p)(g:Family33 p)(P:RowLaw p)(a:ℝ):ℝ:=
  let s:Entries p×ℝ:=(correl P,a)
  c s+lin (k s) (moment P 4)+CubeTensorMoments.bil (g s) (moment P 3) (moment P 3)

def diagFactor {p d}(S:Entries p)(l:Slots p d):ℝ:=∏i,(sqrt (S (l i) (l i)))⁻¹
def corState {p}(s:Entries p×ℝ):Entries p×ℝ:=(corrEntries s.1,s.2)
def toScatter0 {p}(c:Family0 p)(s:Entries p×ℝ):ℝ:=c (corState s)
def toScatter4 {p}(k:Family4 p)(s:Entries p×ℝ)(i:Slots p 4):ℝ:=k (corState s) i*diagFactor s.1 i
def toScatter33 {p}(g:Family33 p)(s:Entries p×ℝ)(i j:Slots p 3):ℝ:=g (corState s) i j*diagFactor s.1 i*diagFactor s.1 j

theorem pull_coefficients_smooth {p}(r:ℕ)(s:Entries p×ℝ)(vp:∀i,0<s.1 i i)(c:Family0 p)(k:Family4 p)(g:Family33 p)
    (sc:ContDiffAt ℝ r c (corState s))(sk:∀i,ContDiffAt ℝ r (fun z=>k z i) (corState s))
    (sg:∀i j,ContDiffAt ℝ r (fun z=>g z i j) (corState s)):
    ContDiffAt ℝ r (toScatter0 c) s ∧ (∀i,ContDiffAt ℝ r (fun z=>toScatter4 k z i) s) ∧
      ∀i j,ContDiffAt ℝ r (fun z=>toScatter33 g z i j) s:=by
  have cs:ContDiffAt ℝ r corState s:=((corr_smooth r vp).comp s contDiffAt_fst).prodMk contDiffAt_snd
  have ds {d}(i:Slots p d):ContDiffAt ℝ r (fun z:Entries p×ℝ=>diagFactor z.1 i) s:=by
    unfold diagFactor
    apply contDiffAt_prod;intro j _
    have ev:ContDiffAt ℝ r (fun z:Entries p×ℝ=>z.1 (i j) (i j)) s:=
      ((contDiff_apply ℝ ℝ _).comp ((contDiff_apply ℝ (Vec p) _).comp contDiff_fst)).contDiffAt
    exact (ev.sqrt (vp _).ne').inv (sqrt_pos.mpr (vp _)).ne'
  exact ⟨sc.comp s cs,fun i=>((sk i).comp s cs).mul (ds i),fun i j=>(((sg i j).comp s cs).mul (ds i)).mul (ds j)⟩

theorem parent_tensor {n p d:ℕ}[NeZero n](x:Rows n p)(l:Slots p d):
    moment (cubeParent x) d l=diagFactor (inSample x) l*ave (fun v=>mark d (centered x v) l):=by
  unfold moment
  rw [standardizedFitted_int x (varianceScale x) (fun y=>mark d y l) (by unfold mark;fun_prop)]
  have f(i:Fin n):mark d (units (varianceScale x) (centered x i)) l=diagFactor (inSample x) l*mark d (centered x i) l:=by
    simp only [mark,units,prod_mul_distrib,diagFactor,varianceScale]
  simp only [f,←Finset.mul_sum,ave];ring

theorem qscatter_sample {p n}[NeZero n](h:ℝ)(x:Rows n p)(sc:(n:ℝ)*h^2=1):
    qscatter (obsData h x)=inSample x:=by
  rw [(observed_centered_chart h x sc).1];funext i j;unfold m2 ave inSample;ring

theorem observed_symbol {p n}[NeZero n](h:ℝ)(x:Rows n p)(sc:(n:ℝ)*h^2=1)(a:ℝ)(c:Family0 p)(k:Family4 p)(g:Family33 p):
    let d:=obsData h x;let s:Entries p×ℝ:=(qscatter d,a);let T:=qthird h d
    h^2*toScatter0 c s+lin (toScatter4 k s) (qfourth h d)+CubeTensorMoments.bil (toScatter33 g s) T T=
      seenSymbol (familySymbol c k g) x a:=by
  intro d s T
  have n0:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  have h2:h^2=(n:ℝ)⁻¹:=by field_simp; linarith only [sc]
  have S:qscatter d=inSample x:=qscatter_sample h x sc
  have proj:corState s=(correl (cubeParent x),a):=by
    unfold corState;dsimp only [s];rw [S,show correl (cubeParent x)=_ from normalized_cov x]
  have q:=observed_centered_chart h x sc
  have m4e(l:Slots p 4):ave (fun i=>mark 4 (centered x i) l)=m4 (centered x) (l 0) (l 1) (l 2) (l 3):=by simp [mark,m4,Fin.prod_univ_four,mul_assoc]
  have m3e(l:Slots p 3):ave (fun i=>mark 3 (centered x i) l)=m3 (centered x) (l 0) (l 1) (l 2):=by simp [mark,m3,Fin.prod_univ_three,mul_assoc]
  change _=familySymbol c k g (cubeParent x) a/(n:ℝ)
  rw [div_eq_inv_mul,←h2]
  dsimp only [familySymbol,toScatter0,toScatter4,toScatter33,T,d,lin,CubeTensorMoments.bil]
  rw [proj];simp only [q.2.1,q.2.2,parent_tensor,m4e,m3e,mul_add,Finset.mul_sum]
  have se:s.1=inSample x:=S
  rw [se]
  congr 1
  · congr 1;apply sum_congr rfl;intro i _;ring
  · apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.observed_symbol
#print axioms SelfNormalized.EmpiricalPrepivot.pull_coefficients_smooth
