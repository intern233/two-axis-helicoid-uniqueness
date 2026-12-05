import TwoAxisHelicoid.PaperRawLargeThirdAxisCylinderObstruction
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.MinimalCurvatureProjectionSection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace
theorem the_unit_second_axis_measures_exactly_the_middle_coordinate (x:E3):
    ‖e2‖=1 ∧ inner ℝ e2 x=x 1 ∧
      fixedNormalProjection e2 x=coordinateToEuclidean ![x 0,0,x 2] ∧
      ‖fixedNormalProjection e2 x‖=‖spatialGraphProjection 0 2 (WithLp.ofLp x)‖ ∧
      ‖fixedNormalProjection e2 x‖≤‖x‖ ∧ |x 1|≤‖x‖:=by
  have unit:‖e2‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num:0≤(1:ℝ))).mp
    change ‖coordinateToEuclidean ![0,1,0]‖^2=1^2
    rw [norm_coord_sq];norm_num
  have mid:inner ℝ e2 x=x 1:=by
    simp [e2,PiLp.inner_apply,Fin.sum_univ_three]
  have proj:fixedNormalProjection e2 x=coordinateToEuclidean ![x 0,0,x 2]:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,←real_inner_comm x e2,mid]
    ext i
    fin_cases i <;> simp [e2]
  have mag:‖fixedNormalProjection e2 x‖=‖spatialGraphProjection 0 2 (WithLp.ofLp x)‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [proj,norm_coord_sq,Complex.sq_norm,Complex.normSq_apply]
    change (x 0)^2+0^2+(x 2)^2=x 0*x 0+x 2*x 2
    ring
  have le:‖fixedNormalProjection e2 x‖≤‖x‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [proj,norm_coord_sq]
    have all:=norm_coord_sq (WithLp.ofLp x)
    change ‖x‖^2=(x 0)^2+(x 1)^2+(x 2)^2 at all
    change (x 0)^2+0^2+(x 2)^2≤‖x‖^2
    linarith only [all,sq_nonneg (x 1)]
  have middle:=abs_real_inner_le_norm e2 x
  rw [mid,unit,one_mul] at middle
  exact ⟨unit,mid,proj,mag,le,middle⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_unit_second_axis_measures_exactly_the_middle_coordinate
