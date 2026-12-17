import ActualSymbol

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.OperatorCylinder
open ProjectionDisk Specification
attribute [local instance] slotLawful
set_option maxHeartbeats 1200000

theorem wordEval_single_left {p} (z b:Plane p) (j:Fin p) : wordEval z b [.inl j]=z j := by
  simp [wordEval,List.count_cons,beq_iff_eq,apply_ite (fun r:ℕ=>_ ^ r),Finset.prod_ite_eq,Finset.prod_ite_eq']
theorem wordEval_single_right {p} (z b:Plane p) (j:Fin p) : wordEval z b [.inr j]=b j := by
  simp [wordEval,List.count_cons,beq_iff_eq,apply_ite (fun r:ℕ=>_ ^ r),Finset.prod_ite_eq,Finset.prod_ite_eq']

abbrev QuadIndex (p:ℕ) := Fin p ⊕ (Fin p×Fin p)
def numeratorWord {p} (i:Fin p) : List (Slot p) := [.inl i]
def squareWord {p} : QuadIndex p → List (Slot p) :=
  Sum.elim (fun i=>[.inr i]) (fun ij=>[.inl ij.1,.inl ij.2])
def squareData {p} {Ω:Type*} (V:Fin p→Ω→ℝ) (R:Matrix (Fin p) (Fin p) ℝ) : QuadIndex p→Ω→ℝ :=
  Sum.elim V (fun ij _=> -R ij.1 ij.2 / 2)

def sampleProjectedTerms {p m:ℕ} {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) (U V:Fin p→Ω→ℝ) (R:Matrix (Fin p) (Fin p) ℝ) : Terms p :=
    literalTerms (m:=m) μ U (squareData V R) numeratorWord squareWord

theorem powerTerm_num {p} {Ω:Type*} (U:Fin p→Ω→ℝ) (z b:Plane p) (x:Ω) :
    powerTerm U numeratorWord z b x=∑i,z i*(U i x:ℂ) := by
  simp only [powerTerm,numeratorWord,wordEval_single_left]
  exact Finset.sum_congr rfl (fun _ _=>mul_comm ..)

theorem powerTerm_sq {p} {Ω:Type*} (V:Fin p→Ω→ℝ) (R:Matrix (Fin p) (Fin p) ℝ) (z b:Plane p) (x:Ω) :
    powerTerm (squareData V R) squareWord z b x =
    (∑i,b i*(V i x:ℂ))-(∑i,∑j,z i*z j*(R i j:ℂ))/2 := by
  unfold powerTerm
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [squareData,squareWord,Sum.elim_inl,Sum.elim_inr,wordEval_single_right,
    show ∀i j:Fin p,wordEval z b [.inl i,.inl j]=z i*z j by
      intro i j; simpa only [wordEval_single_left] using wordEval_append z b [.inl i] [.inl j]]
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [sub_eq_add_neg]
  congr 1
  · apply Finset.sum_congr rfl;intro i _;ring
  · simp only [Finset.sum_div,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring

/-- The explicit signed Gaussian symbol for actual bounded numerator and
observed-scatter vectors, with every deterministic quadratic covariance
subtraction term and the affine part of the square root displayed. -/
theorem projected_sample_symbol {p m:ℕ} {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsFiniteMeasure μ] (U V:Fin p→Ω→ℝ) (R A:Matrix (Fin p) (Fin p) ℝ)
    (hu:∀i,Measurable (U i)) (hv:∀i,Measurable (V i)) (K:ℝ) (hk:0≤K)
    (bu:∀i x,‖U i x‖≤K) (bv:∀i x,‖V i x‖≤K)
    (s t:Vec p) (z:Plane p) {δ:ℝ≥0} (hδ:0<δ) (h1:(δ:ℝ)<1) :
    let c:Plane p := fun i=>((s i*t i:ℝ):ℂ)*z i
    let G := ∑ i,∑j,z i*z j*(R i j:ℂ)
    let S := fun x=>∑i,z i*(U i x:ℂ)
    let T := fun x=> (∑i,(-c i/2)*(V i x:ℂ))-G/2
    orthantJetSymbol A s t (sampleProjectedTerms (m:=m) μ U V R) z = symbolGen A z *
      sourceMarkSum (fun src=>∑d∈Finset.range (m+1),markedRowCoefficient μ S
          (fun x=>T x+∑i,src i*(V i x:ℂ)) d) m (curvatureMultiCoeff c δ) := by
  intro c G S T
  let L:=K+∑ i:Fin p,∑j:Fin p,‖-R i j/2‖
  have row (i:Fin p) : 0≤ ∑ j:Fin p,‖-R i j/2‖ := Finset.sum_nonneg fun _ _=>norm_nonneg _
  have Kl : K≤L := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>row i))
  have bm (j:QuadIndex p) : Measurable (squareData V R j) := by
    cases j with | inl j=>exact hv _ | inr j=>exact measurable_const
  have bb (j:QuadIndex p) (x:Ω) : ‖squareData V R j x‖ ≤ L := by
    cases j with
    | inl j=>exact (bv j x).trans Kl
    | inr j=>exact ((Finset.single_le_sum (fun i _=>norm_nonneg (-R j.1 i/2)) (Finset.mem_univ j.2)).trans
        (Finset.single_le_sum (fun i _=>row i) (Finset.mem_univ j.1))).trans (le_add_of_nonneg_left hk)
  have marks (j:QuadIndex p) : (scatterWord (squareWord j)).length≤2 := by
    cases j <;> simp [squareWord,scatterWord]
  have e:=literal_sample_symbol (m:=m) μ U (squareData V R) numeratorWord squareWord hu bm L
    (hk.trans Kl) (fun i x=>(bu i x).trans Kl) bb (by intro i; simp [scatterWord,numeratorWord]) marks A s t z hδ h1
  have rep (src:Plane p) (x:Ω) : powerTerm (squareData V R) squareWord z (fun i=>src i-c i/2) x
     = T x+∑i,src i*(V i x:ℂ) := by
    rw [powerTerm_sq]
    simp only [T,G,sub_mul,neg_div,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib];ring
  refine e.trans ?_
  congr 2
  funext src
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  · funext x; exact powerTerm_num U z (fun i=>src i-c i/2) x
  · funext x; exact rep src x
end SelfNormalized.OperatorCylinder
