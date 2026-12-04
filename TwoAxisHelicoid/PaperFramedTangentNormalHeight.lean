import TwoAxisHelicoid.PaperRawSingularCenteredGraphs
import TwoAxisHelicoid.RegularGraphCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- The linearized graph height defines an ambient physical normal
coordinate. Its kernel is exactly the tangent plane of the disk. -/
theorem RawSingularCenteredGraph.exists_tangent_normal_coordinate
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {A:BlowdownRegularAtlas s a l S L}
    {o:E3} {R:ℝ} (Q:RawSingularCenteredGraph A o R) (Rp:0<R) :
    ∃ f:E3→L[ℝ]ℝ,∀ v:E3,f v=0 ↔ surfaceCartesianEquiv v∈(fderiv ℝ Q.position 0).range := by
  let D:=fderiv ℝ Q.height 0
  let W:=Q.frame.symm.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap
  let π:=spatialGraphProjection 0 1
  let e: (Fin 3→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj 2
  let f: E3→L[ℝ]ℝ := (e-D.comp π).comp W
  have dif := (Q.graphData 0 (mem_ball_self Rp)).1.differentiableAt (by simp)
  have deriv := Q.frame.hasFDerivAt.comp (0:ℂ)
    ((euclideanGraph_contDiffAt (Q.graphData 0 (mem_ball_self Rp)).1).differentiableAt (by simp)).hasFDerivAt
  have form (z:ℂ) : fderiv ℝ Q.position 0 z=Q.frame ![z.re,z.im,D z] := by
    rw [Q.position_derivative (mem_ball_self Rp),deriv.fderiv]
    change Q.frame (fderiv ℝ (euclideanGraph Q.height) 0 z)=_
    rw [euclideanGraph_fderiv dif]
  have xy (x:Fin 3→ℝ) : π x = ⟨x 0,x 1⟩ := by
    apply Complex.ext <;> simp [π,spatialGraphProjection]
  refine ⟨f,?_⟩
  intro v
  let x:=Q.frame.symm (surfaceCartesianEquiv v)
  change x 2-D (π x)=0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    refine ⟨π x,?_⟩
    change fderiv ℝ Q.position 0 (π x)=_
    rw [form,←show Q.frame x=surfaceCartesianEquiv v from Q.frame.apply_symm_apply _]
    apply congrArg Q.frame
    ext j
    fin_cases j
    · simp [xy]
    · simp [xy]
    · exact h.symm
  · rintro ⟨z,h⟩
    change fderiv ℝ Q.position 0 z=surfaceCartesianEquiv v at h
    rw [form] at h
    have eq : ![z.re,z.im,D z]=x := Q.frame.injective (h.trans (Q.frame.apply_symm_apply _).symm)
    rw [←eq,xy]
    rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.exists_tangent_normal_coordinate
