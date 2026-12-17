import CompactTaylor
open MeasureTheory Set Filter Metric Finset Real
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder
open GaussianOrthant (bil)

def spectralClass (p:ℕ)(κ K η B:ℝ):Set (Entries p×ℝ):=
 {s| ‖s‖≤B ∧ s.2∈Icc η (1-η) ∧ (∀i j,s.1 i j=s.1 j i) ∧ (∀i,s.1 i i=1) ∧ spectrum (Matrix.of s.1) κ K}

theorem spectralClass_compact (p:ℕ)(κ K η B:ℝ):IsCompact (spectralClass p κ K η B):=by
  have e(i j:Fin p):Continuous (fun q:Entries p×ℝ=>q.1 i j):=(continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have qf(x:Vec p):Continuous (fun w:Entries p×ℝ=>bil (Matrix.of w.1) x x):=by simp only [bil,Matrix.of_apply];fun_prop
  have cl:IsClosed {s:Entries p×ℝ|spectrum (Matrix.of s.1) κ K}:=by
    unfold EmpiricalGaussian.spectrum;simp only [setOf_forall];apply isClosed_iInter;intro x;exact (isClosed_le continuous_const (qf x)).inter (isClosed_le (qf x) continuous_const)
  apply (isCompact_closedBall (0:Entries p×ℝ) B).of_isClosed_subset
  · have cs:IsClosed {s:Entries p×ℝ|∀i j,s.1 i j=s.1 j i}:=by
      simp only [setOf_forall];exact isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_eq (e i j) (e j i)))
    have cd:IsClosed {s:Entries p×ℝ|∀i,s.1 i i=1}:=by simp only [setOf_forall];exact isClosed_iInter (fun i=>isClosed_eq (e i i) continuous_const)
    exact (isClosed_le continuous_norm continuous_const).inter ((isClosed_Icc.preimage continuous_snd).inter (cs.inter (cd.inter cl)))
  · intro s hs;exact mem_closedBall_zero_iff.mpr hs.1

def fittedThreshold {p:ℕ}(j:Fin p)(s:Entries p×ℝ):ℝ:=sqrt (s.1 j j)* upperScatterRadius s

/-- Single Taylor neighborhood and quadratic bound for all central levels,
all population correlation matrices in a spectral compact and every face.
The bound remains valid for off-model displacements in the ambient space.
The fitted function agrees with the original threshold throughout the
positive-definite raw scatter region. -/
theorem fitted_uniform_taylor (p:ℕ){κ K η B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2):
  ∃d C:ℝ,0<d ∧ 0≤C ∧ ∀j:Fin (p+1),∀s∈spectralClass (p+1) κ K η B,‖fderiv ℝ (fittedThreshold j) s‖≤C ∧
    ∀h:Entries (p+1)×ℝ,‖h‖≤d → |fittedThreshold j (s+h)-fittedThreshold j s-(fderiv ℝ (fittedThreshold j) s) h|≤C*‖h‖^2:=by
  let S:=spectralClass (p+1) κ K η B
  have sm(j:Fin (p+1))(s:Entries (p+1)×ℝ)(hs:s∈S):ContDiffAt ℝ 2 (fittedThreshold j) s:=by
    rcases hs with ⟨_,ha,sy,dg,sp⟩
    let R:=Matrix.of s.1;let A:=factorOf R
    have sT:R.transpose=R:=Matrix.ext (fun i j=>sy j i)
    have g:gram A=R:=gram_factorOf R (ps_of_spectrum R sT kp.le sp)
    have d0(i):0<s.1 i i:=by rw [dg];norm_num
    have corr:gram A=Matrix.of (CubeDensityChart.corrEntries s.1):=by
      rw [g];ext i j;change s.1 i j=s.1 i j/(sqrt (s.1 i i)*sqrt (s.1 j j));simp [dg]
    have rsp:spectrum (gram A) κ K:=g ▸ sp
    have dc:ContDiffAt ℝ 2 (fun s:Entries (p+1)×ℝ=>s.1 j j) s:=(((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec (p+1)) j)).comp contDiff_fst).contDiffAt
    exact (dc.sqrt (d0 j).ne').mul (scatterRadius_smooth 2 (by decide) A s.1 d0 corr kp Kp rsp ep eu ha).1
  choose d C pd c0 bound using fun j=>compact_taylor (fittedThreshold j) S (spectralClass_compact ..) (sm j)
  let d0:=Finset.univ.inf' Finset.univ_nonempty d
  let C0:=Finset.univ.sup' Finset.univ_nonempty C
  have dp:0<d0:=(Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _=>pd j)
  have lb(j):d0≤d j:=Finset.inf'_le _ (Finset.mem_univ j)
  have ub(j):C j≤C0:=Finset.le_sup' _ (Finset.mem_univ j)
  refine ⟨d0,C0,dp,(c0 0).trans (ub 0),?_⟩
  intro j s hs;obtain ⟨bd,rem⟩:=bound j s hs
  exact ⟨bd.trans (ub j),fun h hh=>(rem h (hh.trans (lb j))).trans (mul_le_mul_of_nonneg_right (ub j) (sq_nonneg _))⟩

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.fitted_uniform_taylor
