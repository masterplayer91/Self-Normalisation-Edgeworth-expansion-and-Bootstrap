import ProjectionGaussian
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real Finset CylinderDerivative
open scoped BigOperators Matrix

theorem slotInj {p k} (e:Fin k↪Fin p):Function.Injective (slotMap e):=by
  intro x y h;cases x <;> cases y <;> simp_all [slotMap,e.injective.eq_iff]

theorem squareSign {k} (s:Vec k) (hs:∀i,s i*s i=1) (i:Slot k):signAt s i*signAt s i=1:=by
  cases i with | inl i=>exact hs i | inr i=>simp [signAt]

theorem squareWordSign {k} (s:Vec k) (hs:∀i,s i*s i=1) (w:List (Slot k)):wordSign s w*wordSign s w=1:=by
  induction w with
  | nil=>simp [wordSign]
  | cons j w ih=>
    change (signAt s j*wordSign s w)*(signAt s j*wordSign s w)=1
    calc _=(signAt s j*signAt s j)*(wordSign s w*wordSign s w):=by ring
         _=1:=by rw [squareSign s hs,ih,one_mul]

theorem paramUpdate {p k}(e:Fin k↪Fin p)(s:Vec k)(v:Params p)(j:Slot k)(t:ℝ):
    lowerParam e s (Function.update v (slotMap e j) (v (slotMap e j)+t))=
    Function.update (lowerParam e s v) j (lowerParam e s v j+signAt s j*t):=by
  funext i;by_cases eq:i=j
  · subst i;simp [lowerParam,mul_add]
  · have eq':slotMap e i≠slotMap e j:=fun z=>eq (slotInj e z)
    simp [lowerParam,eq,eq']

theorem evalLowerRelated {p k}(e:Fin k↪Fin p)(s:Vec k)(hs:∀i,s i*s i=1)
    (F:Params p→ℝ)(G:Params k→ℝ)(h:∀v,F v=G (lowerParam e s v))(w:List (Slot k))(v:Params p):
    evalWord F (w.map (slotMap e)) v=wordSign s w*evalWord G w (lowerParam e s v):=by
  induction w generalizing v with
  | nil=>simpa [wordSign,evalWord] using h v
  | cons j w ih=>
    let R:=lowerParam e s v
    let f:ℝ→ℝ:=fun z=>evalWord G w (Function.update R j (R j+z))
    change deriv (fun t=>evalWord F (w.map (slotMap e)) (Function.update v (slotMap e j) (v (slotMap e j)+t))) 0=
      (signAt s j*wordSign s w)*deriv f 0
    have ee (t:ℝ):evalWord F (w.map (slotMap e)) (Function.update v (slotMap e j) (v (slotMap e j)+t))=
        wordSign s w*f (signAt s j*t):=by rw [ih,paramUpdate]
    simp_rw [ee];rw [deriv_const_mul_field]
    rcases mul_self_eq_one_iff.mp (squareSign s hs j) with sj|sj
    · simp [sj]
    · simp only [sj,neg_one_mul,deriv_comp_neg,neg_zero];ring

def labEmbedding {p k r} (e:Fin k↪Fin p): (Fin r→Fin k)↪(Fin r→Fin p) where
  toFun z:=e ∘ z
  inj' z y h:=funext fun i=>e.injective (congrFun h i)

theorem sumLabels {p k r} (e:Fin k↪Fin p) (f:(Fin r→Fin p)→ℝ)
    (miss:∀z i,z i∉Set.range e→f z=0): ∑z,f z=∑l:Fin r→Fin k,f (e ∘ l):=by
  classical
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map (labEmbedding e (r:=r))))]
  · rw [Finset.sum_map];rfl
  · intro z _ hz;by_contra wrong
    have i (a:Fin r):z a∈Set.range e:=by by_contra b;exact wrong (miss z a b)
    let u:Fin r→Fin k:=fun j=>(i j).choose
    have ok:labEmbedding e u=z:=funext fun j=>(i j).choose_spec
    exact hz (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,ok⟩)

theorem boxLower {p k} (e:Fin k↪Fin p)(m:ℕ)(f:List (Slot p)→ℝ)(g:List (Slot k)→ℝ)
    (same:∀w,f (w.map (slotMap e))=g w)
    (miss:∀(w:List (Slot p)) (a:Slot p),a∈w → Index a∉Set.range e→f w=0):
    boxAction m f=boxAction m g:=by
  classical
  unfold boxAction boxAt;apply Finset.sum_congr rfl;intro d _;apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro pat _;split_ifs with gd
  · rw [sumLabels e]
    · apply Finset.sum_congr rfl;intro z _
      have eq: List.ofFn (make pat (e ∘ z))=(List.ofFn (make pat z)).map (slotMap e):=by
        rw [List.map_ofFn];congr 1;funext i;cases hp:pat i <;> simp [make,hp,slotMap]
      rw [eq,same]
    · intro z i absent;apply miss _ (make pat z i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
      cases hp:pat i <;> simpa [make,Index,hp] using absent
  · rfl

/-- Projection consistency on arbitrary Borel sets of the entire signed
cutoff differential law. The sample size, cutoff, and Taylor cap are identical
on both sides, and no population regularity assumptions enter this identity. -/
theorem testedQmLower {p k}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(C:Matrix (Fin k) (Fin k) ℝ)
    (e:Fin k↪Fin p)(s:Vec k)(hs:∀i,s i*s i=1)(hC:rowFactor A e s*(rowFactor A e s).transpose=C*C.transpose)
    (τ:ℝ)(n m:ℕ)(B:Set (Vec k))(hB:MeasurableSet B):
    testedQm P τ n m A (selectOriented e s ⁻¹' B)=testedQm (lowerLaw P e s) τ n m C B:=by
  apply boxLower e
  · intro w
    have h:=evalLowerRelated e s hs _ _ (boundaryLower A C e s hC B hB) w 0
    have v:lowerParam e s 0=0:=by funext j;simp [lowerParam]
    rw [v] at h;rw [h,QmLower P e s hs]
    ring
  · intro w a member absent
    have supported:supportedEvent (Set.range e) (selectOriented e s ⁻¹' B):=by
      intro x y agree;change selectOriented e s x∈B↔selectOriented e s y∈B
      rw [show selectOriented e s x=selectOriented e s y from funext fun j=>by simp [selectOriented,agree _ ⟨j,rfl⟩]]
    have h:=gaussian_cylinder_word_zero A supported w ⟨a,member,absent⟩
    rw [h];simp

end SelfNormalized.RowCoefficient
