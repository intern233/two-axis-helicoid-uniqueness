import TwoAxisHelicoid.PaperCenteredGraphSideFunction
import TwoAxisHelicoid.PaperMovingPlaqueCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff RealInnerProductSpace
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
variable {A:BlowdownRegularAtlas s a l S L} {b:E3} {r:ℝ}

/-- The true tangent-plane equation of the singular minimal plaque: its
defining function is differentiable and its differential has full rank at
the center, including plaques whose chosen graph frame is slightly tilted. -/
theorem RawSingularCenteredGraph.center_gap_is_regular (P:RawSingularCenteredGraph A b r) (rp:0<r) :
    P.heightGap b=0 ∧ DifferentiableAt ℝ P.heightGap b ∧ fderiv ℝ P.heightGap b≠0 := by
  let C:=P.frame.symm.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap
  let π:=spatialGraphProjection 0 1
  let H: (Fin 3→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj 2
  let D: E3→L[ℝ]ℝ:=(H.comp C)-(fderiv ℝ P.height 0).comp (π.comp C)
  have loc:P.localCoordinates=(fun y=>C (y-b)):=rfl
  have base:P.basePoint=(fun y=>π (C (y-b))):=rfl
  have cent:P.heightGap b=0:=by simp [RawSingularCenteredGraph.heightGap,P.basePoint_center,loc,P.zero_height]
  have atC:HasFDerivAt (fun y=>C (y-b)) C b:=by
    convert C.hasFDerivAt.comp b ((hasFDerivAt_id b).sub_const b) using 1
    all_goals rfl
  have atπ:HasFDerivAt P.basePoint (π.comp C) b:=π.hasFDerivAt.comp b atC
  have hP:HasFDerivAt P.height (fderiv ℝ P.height 0) (P.basePoint b):=P.basePoint_center ▸ ((P.graphData _ (mem_ball_self rp)).1.differentiableAt (by simp)).hasFDerivAt
  have eq:HasFDerivAt P.heightGap D b:=(H.hasFDerivAt.comp b atC).sub (hP.comp b atπ)
  refine ⟨cent,eq.differentiableAt,?_⟩
  rw [eq.fderiv]
  let v:Fin 3→ℝ:=![0,0,1]
  let e:=coordinateToEuclidean (P.frame v)
  have ce:C e=v:=P.frame.symm_apply_apply v
  have pv:π v=0:=by apply Complex.ext <;> rfl
  have vertical:D e=1:=by
    change H (C e)-fderiv ℝ P.height 0 (π (C e))=1
    rw [ce,pv,map_zero,sub_zero]
    rfl
  intro zero
  rw [zero] at vertical
  exact zero_ne_one vertical

theorem RawSingularCenteredGraph.center_gap_annihilates_tangent (P:RawSingularCenteredGraph A b r) (rp:0<r) (v:ℂ) :
    fderiv ℝ P.heightGap b (coordinateToEuclidean (fderiv ℝ P.position 0 v))=0 := by
  let Z:=coordinateToEuclidean ∘ P.position
  have pos:Z 0=b:=(congrArg coordinateToEuclidean P.position_zero).trans (surfaceEuclidean_toCartesian _)
  have D:HasFDerivAt P.heightGap (fderiv ℝ P.heightGap b) (Z 0):=by rw [pos];exact (P.center_gap_is_regular rp).2.1.hasFDerivAt
  have sp:ContDiffAt ℝ 2 P.position 0:=(P.patch (le_refl r)).smoothAt 0 (mem_ball_self rp)
  have dZ:=coordinateToEuclidean.hasFDerivAt.comp 0 ((sp.differentiableAt (by simp)).hasFDerivAt)
  have whole:=D.comp 0 dZ
  have eq:∀ z:ℂ,P.heightGap (Z z)=0:=by
    intro z
    have lc:P.localCoordinates (Z z)=euclideanGraph P.height z:=by
      change P.frame.symm (WithLp.ofLp (coordinateToEuclidean (P.frame (euclideanGraph P.height z)+WithLp.ofLp b)-b))=_
      rw [map_add,show coordinateToEuclidean (WithLp.ofLp b)=b from surfaceEuclidean_toCartesian b,add_sub_cancel_right]
      exact P.frame.symm_apply_apply _
    change P.localCoordinates (Z z) 2-P.height (P.basePoint (Z z))=0
    have bp:P.basePoint (Z z)=z:=by apply Complex.ext <;> change P.localCoordinates (Z z) _=_ <;> rw [lc] <;> rfl
    rw [lc,bp];exact sub_self _
  have he:(P.heightGap ∘ Z)=(fun _=>0):=funext eq
  have result:=whole.fderiv
  change fderiv ℝ (P.heightGap ∘ Z) 0=_ at result
  simp only [he,fderiv_fun_const] at result
  exact (DFunLike.congr_fun result v).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.center_gap_is_regular
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.center_gap_annihilates_tangent
