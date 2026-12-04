import TwoAxisHelicoid.PaperSingularPlaqueTangentEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff RealInnerProductSpace
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
variable {A:BlowdownRegularAtlas s a l S L} {b:E3} {r:ℝ}

def RawSingularCenteredGraph.horizontalProjection (P:RawSingularCenteredGraph A b r) : E3→L[ℝ]ℂ :=
  (spatialGraphProjection 0 1).comp (P.frame.symm.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)

theorem RawSingularCenteredGraph.horizontalProjection_basePoint (P:RawSingularCenteredGraph A b r) (v:E3) :
    P.basePoint v=P.horizontalProjection (v-b):=rfl

/-- In the same physical graph coordinates the joint horizontal projection
and normal gap differential have a bounded inverse on their range. -/
theorem RawSingularCenteredGraph.horizontal_gap_coordinates_control_ambient_norm
    (P:RawSingularCenteredGraph A b r) (rp:0<r) :
    ∃ K:ℝ,0<K ∧ ∀ v:E3,‖v‖≤K*(‖P.horizontalProjection v‖+|fderiv ℝ P.heightGap b v|) := by
  let C:=P.frame.symm.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap
  let H: (Fin 3→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj 2
  let π:=P.horizontalProjection
  let D:=fderiv ℝ P.heightGap b
  have atC:HasFDerivAt (fun y=>C (y-b)) C b:=by
    convert C.hasFDerivAt.comp b ((hasFDerivAt_id b).sub_const b) using 1
    all_goals rfl
  have atπ:HasFDerivAt P.basePoint π b:= (spatialGraphProjection 0 1).hasFDerivAt.comp b atC
  have hP:HasFDerivAt P.height (fderiv ℝ P.height 0) (P.basePoint b):=P.basePoint_center ▸ ((P.graphData _ (mem_ball_self rp)).1.differentiableAt (by simp)).hasFDerivAt
  have eq:D=H.comp C-(fderiv ℝ P.height 0).comp π:=
    (show HasFDerivAt P.heightGap _ b from (H.hasFDerivAt.comp b atC).sub (hP.comp b atπ)).fderiv
  let T:=π.prod D
  have inj:Injective T:=by
    apply (injective_iff_map_eq_zero T).2
    intro v hv
    have pz:π v=0:=congrArg Prod.fst hv
    have dz:D v=0:=congrArg Prod.snd hv
    rw [eq] at dz
    change H (C v)-fderiv ℝ P.height 0 (π v)=0 at dz
    rw [pz,map_zero,sub_zero] at dz
    have rz:C v 0=0:=congrArg Complex.re pz
    have iz:C v 1=0:=congrArg Complex.im pz
    have zv:C v=0:=by funext i;fin_cases i <;> first | exact rz | exact iz | exact dz
    have v0:surfaceCartesianEquiv v=0:=P.frame.symm.injective (zv.trans P.frame.symm.map_zero.symm)
    exact surfaceCartesianEquiv.injective (by rwa [map_zero])
  obtain ⟨K,pos,lower⟩:=T.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro v
  have z:=lower.le_mul_dist v 0
  change dist v 0≤(K:ℝ)*dist (T v) (T 0) at z
  rw [map_zero,dist_zero_right,dist_zero_right] at z
  have h:‖T v‖≤‖π v‖+|D v|:=by
    change max ‖π v‖ ‖D v‖≤_
    rw [Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact z.trans ((mul_le_mul_of_nonneg_left h K.coe_nonneg).trans (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤K+1) (add_nonneg (norm_nonneg _) (abs_nonneg _))))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.horizontalProjection
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.horizontal_gap_coordinates_control_ambient_norm
