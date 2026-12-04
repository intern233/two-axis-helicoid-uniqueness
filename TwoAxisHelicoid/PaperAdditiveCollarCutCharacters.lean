import TwoAxisHelicoid.PaperUniqueGeometricIntersectionForm

/-! Pulling back the circle degree character is additive under pointwise
addition of cut maps, and constant maps give the zero character. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinCutCharacter (f : C(Y,OrientationCircle)) : geometricSingularH1 Y →ₗ[ZMod 2] ZMod 2 :=
  (geometricSingularH1Map f ≫ spinOrientationDegreeCharacter).hom

omit [ChartedSpace ℂ Y] in
theorem spinCutCharacter_circle (f : C(Y,OrientationCircle)) (u : C(OrientationCircle,Y)) :
    spinCutCharacter f (geometricCircleHomologyClass u)=spinOrientationDegreeCharacter (geometricCircleHomologyClass (f.comp u)) := by
  change spinOrientationDegreeCharacter (geometricSingularH1Map f (geometricCircleHomologyClass u))=_
  rw [geometricCircleHomologyClass_map]

theorem spinCutCharacter_add (gen : spinEmbeddedCirclesGenerate Y) (f g : C(Y,OrientationCircle)) :
    spinCutCharacter (f+g)=spinCutCharacter f+spinCutCharacter g := by
  apply gen.ext_duals
  intro u
  simp only [SpinEmbeddedCircle.homology,LinearMap.add_apply,spinCutCharacter_circle]
  obtain ⟨n,F,cf,ef,pf⟩ := orientationCircle_degree_exists (f.comp u.curve.map).continuous
  obtain ⟨m,G,cg,eg,pg⟩ := orientationCircle_degree_exists (g.comp u.curve.map).continuous
  have plus : HasOrientationCircleDegree ((f+g).comp u.curve.map) (n+m) := by
    refine ⟨F+G,cf.add cg,fun r=>?_,fun r=>?_⟩
    · change ((F r+G r:ℝ):OrientationCircle)=_
      rw [AddCircle.coe_add,ef,eg]
      rfl
    · simp only [Pi.add_apply,pf,pg,Int.cast_add]
      ring
  rw [spinOrientationDegreeCharacter_apply _ plus,spinOrientationDegreeCharacter_apply _ ⟨F,cf,ef,pf⟩,
    spinOrientationDegreeCharacter_apply _ ⟨G,cg,eg,pg⟩,Int.cast_add]

theorem spinCutCharacter_const (gen : spinEmbeddedCirclesGenerate Y) (b : OrientationCircle) :
    spinCutCharacter (ContinuousMap.const Y b)=0 := by
  apply gen.ext_duals
  intro u
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [SpinEmbeddedCircle.homology,spinCutCharacter_circle,spinOrientationDegreeCharacter_apply _ (n:=0)]
  · rfl
  · exact ⟨fun _=>c,continuous_const,fun _=>rfl,fun _=>by simp⟩

def spinCutAddChar (gen : spinEmbeddedCirclesGenerate Y) :
    C(Y,OrientationCircle) →+ (geometricSingularH1 Y →ₗ[ZMod 2] ZMod 2) where
  toFun := spinCutCharacter
  map_zero' := spinCutCharacter_const gen 0
  map_add' := spinCutCharacter_add gen

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCutAddChar
