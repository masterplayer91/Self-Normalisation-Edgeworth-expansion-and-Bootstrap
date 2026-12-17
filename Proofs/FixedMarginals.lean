import FixedSelection
import PhysicalSelection
namespace SelfNormalized.FixedRectangle
noncomputable section
open MeasureTheory Specification Experiments RowCoefficient OperatorCylinder Finset Real PopulationAssembly CylinderDerivative
open scoped BigOperators Matrix

theorem componentSelect {p k n}(e:Fin k↪Fin p)(sg:Vec k)(hs:∀i,sg i*sg i=1)(x:Rows n p)(i:Fin k):
    component (selectArray e sg x) i=sg i*component x (e i):=by
  have sq:(sg i)^2=1:=by simpa only [pow_two] using hs i
  simp only [component,columnNorm,selectArray,selectOriented,mul_pow,sq,one_mul,←Finset.mul_sum];ring

/-- The literal self-normalized experiment commutes with every signed projection at atoms too. -/
theorem rectangleMassLower {p k n}(P:RowLaw p)(e:Fin k↪Fin p)(sg:Vec k)(hs:∀i,sg i*sg i=1)(B:Set (Vec k))(hb:MeasurableSet B):
    rectangleMass P n (selectOriented e sg ⁻¹' B)=rectangleMass (lowerLaw P e sg) n B:=by
  let f:Rows n k→Vec k:=fun x j=>component x j
  have mf:Measurable f:=by dsimp [f,component,columnNorm];fun_prop
  have h:=sampleProjection (n:=n) P e sg
  change (rowArray n P).real _=(rowArray n (lowerLaw P e sg)).real (f ⁻¹' B)
  rw [←h.map_eq,map_measureReal_apply h.measurable (mf hb)]
  congr 1;ext x
  change selectOriented e sg (fun j=>component x j)∈B ↔ f (selectArray e sg x)∈B
  rw [show f (selectArray e sg x)=_ from funext (componentSelect e sg hs x)]
  rfl

private theorem edgeLower {p k} (P:RowLaw p)(e:Fin k↪Fin p)(sg:Vec k)(hs:∀i,sg i*sg i=1)
    (s j:ℕ)(w:List (Slot k)):wordCoefficient (edgeJet (lowerLaw P e sg) s j) w=
      wordSign sg w*wordCoefficient (edgeJet P s j) (w.map (slotMap e)):=by
  have hg (v:List (Slot k)):genuine (lowerLaw P e sg) s v=wordSign sg v*genuine P s (v.map (slotMap e)):=by
    unfold genuine;rw [gradeMap];split
    · exact cwLowerRelated _ _ _ _ (rawLower P e sg hs) _
    · ring
  simp only [edgeJetWord,gradeMap,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [wordPowerLower _ _ _ _ hg]
  split_ifs <;> ring

theorem coefficientLower {p k}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(C:Matrix (Fin k) (Fin k) ℝ)
    (e:Fin k↪Fin p)(sg:Vec k)(hs:∀i,sg i*sg i=1)
    (eq:rowFactor A e sg*(rowFactor A e sg).transpose=C*C.transpose)(B:Set (Vec k))(hb:MeasurableSet B)(s j:ℕ):
    signedCoefficient P A (selectOriented e sg ⁻¹' B) s j=signedCoefficient (lowerLaw P e sg) C B s j:=by
  rw [←actualEdgeAction P A _ s j (3*j) le_rfl,←actualEdgeAction _ C B s j (3*j) le_rfl]
  apply boxLower e
  · intro w
    have h:=evalLowerRelated e sg hs _ _ (boundaryLower A C e sg eq B hb) w 0
    have v:lowerParam e sg 0=0:=by funext z;simp [lowerParam]
    rw [v] at h;rw [h,edgeLower P e sg hs];ring
  · intro w a member absent
    have support:supportedEvent (Set.range e) (selectOriented e sg ⁻¹' B):=by
      intro x y agree;change selectOriented e sg x∈B↔selectOriented e sg y∈B
      rw [show selectOriented e sg x=selectOriented e sg y from funext fun j=>by simp [selectOriented,agree _ ⟨j,rfl⟩]]
    rw [gaussian_cylinder_word_zero A support w ⟨a,member,absent⟩];simp

/-- The same selected row law gives the exact projection of every genuine population
Edgeworth term, with the signs on the numerator and the scatter unchanged. -/
theorem expansionLower {p k}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(C:Matrix (Fin k) (Fin k) ℝ)
    (e:Fin k↪Fin p)(sg:Vec k)(hs:∀i,sg i*sg i=1)
    (eq:rowFactor A e sg*(rowFactor A e sg).transpose=C*C.transpose)(B:Set (Vec k))(hb:MeasurableSet B)(s n:ℕ):
    expansion P A (selectOriented e sg ⁻¹' B) s n=expansion (lowerLaw P e sg) C B s n:=by
  have v:lowerParam e sg 0=0:=by funext z;simp [lowerParam]
  simp only [expansion,boundaryLower A C e sg eq B hb,v,coefficientLower P A C e sg hs eq B hb]
end
end SelfNormalized.FixedRectangle
