import ProjectedIid
import SamePhysicalLaw

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder

def loadedCovariance {p k} (P:RowLaw p) (I:Finset (Fin p)) (D:Fin k→Fin p→ℝ) (n:ℕ)
    (i j:Fin k) : ℝ := n*∑l∈I,∑u∈I,D i l*D j u*correl P l u

def affineLoads {p k} (F:Fin k→Fin p→ℝ) (t:Vec k) (i:Fin k) (j:Fin p) :ℝ := -t i/2*F i j

theorem load_gaussian {p k} (P:RowLaw p) (I:Finset (Fin p)) (D:Fin k→Fin p→ℝ) (n:ℕ) (z:Plane k) :
    gaussianQuadratic P I (contractedSource z D) n=∑i,∑j,z i*z j*(loadedCovariance P I D n i j:ℂ) := by
  let f:= fun (l u:Fin p) (i j:Fin k)=> z i*z j*(D i l:ℂ)*(D j u:ℂ)*(correl P l u:ℂ)
  have cross (l u:Fin p): contractedSource z D l*contractedSource z D u*(correl P l u:ℂ)=∑i,∑j,f l u i j := by
    unfold contractedSource
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _;unfold f;ring
  have swap (l:Fin p) : (∑u∈I, ∑i,∑j,f l u i j)=∑i,∑j,∑u∈I,f l u i j :=by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
  unfold gaussianQuadratic
  simp_rw [cross,swap]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  simp only [loadedCovariance,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro l _
  apply Finset.sum_congr rfl;intro u _;unfold f;ring

theorem gram_symbol {k} (A R:Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (z:Plane k) :
    symbolGen A z=Complex.exp ((∑i,∑j,z i*z j*(R i j:ℂ))/2) := by
  unfold symbolGen
  congr 2
  rw [←fac];simp only [Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  let f:=fun (l i j:Fin k)=>z i*z j*((A i l:ℂ)*(A j l:ℂ))
  have sq (l:Fin k) : (∑i,z i*(A i l:ℂ))^2=∑i,∑j,f l i j := by
    rw [pow_two,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;unfold f;ring
  simp_rw [sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]

def loadedNum {p k n} (I:Finset (Fin p)) (D:Fin k→Fin p→ℝ) (τ:ℝ) (j:Fin k) (x:Fin n→Vec p) :=
  ∑ l,realLinear I (D j) τ (x l)
def loadedSc {p k n} (I:Finset (Fin p)) (F:Fin k→Fin p→ℝ) (τ:ℝ) (j:Fin k) (x:Fin n→Vec p) :=
  realMarkTotal I (F j) τ x
def loadedMomentTerms {p k} (P:RowLaw p) (I:Finset (Fin p)) (D F:Fin k→Fin p→ℝ) (n m:ℕ) (τ:ℝ) : Terms k :=
  sampleProjectedTerms (m:=m) (Measure.pi fun _:Fin n=>(P:Measure (Vec p))) (loadedNum I D τ) (loadedSc I F τ) (loadedCovariance P I D n)

theorem loaded_linear {p k n} (I:Finset (Fin p)) (D:Fin k→Fin p→ℝ) (τ:ℝ) (z:Plane k) (x:Fin n→Vec p) :
    (∑i,z i*(loadedNum I D τ i x:ℂ))=rowTotal (complexLinear I (contractedSource z D) τ) x :=by
  simp only [loadedNum,rowTotal,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro l _
  simp only [realLinear,complexLinear,contractedSource,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem loaded_square {p k n} (I:Finset (Fin p)) (F:Fin k→Fin p→ℝ) (τ:ℝ) (z:Plane k) (x:Fin n→Vec p) :
    (∑i,z i*(loadedSc I F τ i x:ℂ))=rowTotal (complexSquares I (contractedSource z F) τ) x :=by
  simp only [loadedSc,realMarkTotal,rowTotal,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro l _
  simp only [realSquares,complexSquares,contractedSource,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem affine_contract {p k} (F:Fin k→Fin p→ℝ) (t:Vec k) (z:Plane k):
    contractedSource z (affineLoads F t)=contractedSource (fun i=>-((t i:ℂ)*z i)/2) F :=by
  funext j;unfold contractedSource affineLoads
  apply Finset.sum_congr rfl;intro i _;push_cast;ring

theorem loaded_bounds {p k n} (I:Finset (Fin p)) (D F:Fin k→Fin p→ℝ) (τ:ℝ):
    ∃K:ℝ,0≤K ∧ ∀(i:Fin k),Measurable (loadedNum (n:=n) I D τ i) ∧ Measurable (loadedSc (n:=n) I F τ i) ∧
      ∀x:Fin n→Vec p,‖loadedNum I D τ i x‖≤K ∧ ‖loadedSc I F τ i x‖≤K := by
  classical
  let num:=fun i j=>(D i j:ℂ)
  let sq:=fun i j=>(F i j:ℂ)
  have cut (i:Fin k) := truncated_source_bounds (k:=0) I (num i) (sq i) (fun _=>0) τ
  choose b b0 bd using cut
  let M:=∑i,b i
  have M0:0≤M:=Finset.sum_nonneg (fun i _=>b0 i)
  refine ⟨n*M,by positivity,fun i=>?_⟩
  have h1 (f:Vec p→ℂ) (hm:Measurable f):Measurable (rowTotal (n:=n) f) :=Finset.measurable_sum _ (fun j _=>hm.comp (measurable_pi_apply j))
  obtain ⟨ma,mb⟩:=complexSource_measurable I (num i) (sq i) τ
  have ncoe (x:Fin n→Vec p) : (loadedNum I D τ i x:ℂ)=rowTotal (complexLinear I (num i) τ) x :=
    by simp [loadedNum,rowTotal,realLinear,complexLinear,num,Complex.ofReal_sum,Complex.ofReal_mul]
  have scoe (x:Fin n→Vec p) : (loadedSc I F τ i x:ℂ)=rowTotal (complexSquares I (sq i) τ) x :=
    by simp [loadedSc,realMarkTotal,rowTotal,realSquares,complexSquares,sq,Complex.ofReal_sum,Complex.ofReal_pow]
  have e (x:Fin n→Vec p) : loadedNum I D τ i x=(rowTotal (complexLinear I (num i) τ) x).re := by rw [←ncoe];rfl
  have f (x:Fin n→Vec p) : loadedSc I F τ i x=(rowTotal (complexSquares I (sq i) τ) x).re := by rw [←scoe];rfl
  refine ⟨(funext e) ▸ Complex.measurable_re.comp (h1 _ ma),(funext f) ▸ Complex.measurable_re.comp (h1 _ mb),?_⟩
  intro x
  have bi:b i≤M:=Finset.single_le_sum (fun j _=>b0 j) (Finset.mem_univ i)
  have ub (g:Vec p→ℂ) (h:∀x,‖g x‖≤b i) : ‖rowTotal (n:=n) g x‖≤n*M :=
    (norm_sum_le ..).trans (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(h (x j)).trans bi))
  rw [←Complex.norm_real,←Complex.norm_real (loadedSc I F τ i x),ncoe,scoe]
  exact ⟨ub _ (fun y=>(bd i y).1),ub _ (fun y=>(bd i y).2.1)⟩

theorem loaded_orthant_symbol {p k n m} (P:RowLaw p) (I:Finset (Fin p)) (D F:Fin k→Fin p→ℝ) (τ:ℝ)
    (A:Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=loadedCovariance P I D n)
    (t:Vec k) (z:Plane k) {δ:ℝ≥0} (hδ:0<δ) (δ1:(δ:ℝ)<1) :
    let a:=contractedSource z D
    let e:=contractedSource z (affineLoads F t)
    let G:=gaussianQuadratic P I a n
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    let c:=fun i=>z i*(t i:ℂ)
    orthantJetSymbol A (1:Vec k) t (loadedMomentTerms P I D F n m τ) z =
      Complex.exp (G/2)*sourceMarkSum (fun src=>∑j∈Finset.range (m+1),markedRowCoefficient μ
       (rowTotal (complexLinear I a τ))
       (fun x=>rowTotal (complexSquares I e τ) x-G/2 +∑i,src i*(loadedSc I F τ i x:ℂ)) j)
       m (curvatureMultiCoeff c δ) := by
  intro a e G μ c
  obtain ⟨K,K0,all⟩:=loaded_bounds (n:=n) I D F τ
  have ee:=projected_sample_symbol (m:=m) μ (loadedNum I D τ) (loadedSc I F τ) (loadedCovariance P I D n) A
    (fun i=>(all i).1) (fun i=>(all i).2.1) K K0 (fun i x=>(all i).2.2 x |>.1)
    (fun i x=>(all i).2.2 x |>.2) (1:Vec k) t z hδ δ1
  have s (x:Fin n→Vec p) : (∑i,-((t i:ℂ)*z i)/2*(loadedSc I F τ i x:ℂ))=rowTotal (complexSquares I e τ) x :=by
    unfold e;rw [affine_contract,←loaded_square]
  have c2:(fun i=>(t i:ℂ)*z i)=c:=by funext i;exact mul_comm ..
  rw [show symbolGen A z=Complex.exp (G/2) by rw [gram_symbol _ _ fac,←load_gaussian]] at ee
  simpa only [loadedMomentTerms,Pi.one_apply,one_mul,←load_gaussian,loaded_linear,s,c2] using ee
end SelfNormalized.CutProjection
