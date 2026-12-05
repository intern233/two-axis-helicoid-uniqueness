import TwoAxisHelicoid.PaperACompactGenuineShallowMaterialGraphPreventsEveryConnectedOriginalSetWhoseMiddleHeightBandProjectsIntoItsInteriorFromCrossingBothSidesRegardlessOfPathLength
import TwoAxisHelicoid.UniformTangentGraphTilt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Test opposite genuine material chords of a tangent graph against one
shallow barrier. The linear height term is bounded by the center's
distance in height from the barrier, its width, and the quadratic
curvature error. -/
theorem one_shallow_material_section_bounds_every_tangential_height_slope_of_a_true_curvature_bounded_graph
    {M:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M]{Y:M→Fin 3→ℝ}
    (emb:IsEmbedding Y)(reg:∀q,RegularImmersionChart Y (chartAt ℂ q))
    {N:M→E3}(unitN:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {p:M}{B R:ℝ}(Bp:0≤B)(G:UniformTangentGraph Y N p B R)
    {n:E3}(unit:‖n‖=1)(h:ℝ){W:Set ℂ}(wc:IsCompact W){δ:ℝ}(dp:0<δ):
    let X:=coordinateToEuclidean ∘ Y
    let H:=fun x:E3=>inner ℝ n x
    let P:=concentrationPlaneProjection unit
    (∃F:C(W,M),∀v:W,P (X (F v))=v.val ∧ |H (X (F v))-h|<δ ∧ F v∈OriginalProjectionChartRegion (P ∘ X)) →
    (∀u∈ball (0:normalReferencePlane (N p)) R,P (X (G.parameter u))∈interior W) →
    ∀u∈ball (0:normalReferencePlane (N p)) R,|inner ℝ n (u:E3)|≤|H (X p)-h|+δ+8*B*‖u‖^2 := by
  intro X H P sect guard
  obtain ⟨F,sec⟩:=sect
  let C:=G.parameter '' ball (0:normalReferencePlane (N p)) R
  have con:IsPreconnected C:=(convex_ball _ _).isPreconnected.image _ G.continuous
  have ex:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp emb
  have sep:=a_compact_shallow_material_section_blocks_every_connected_material_set_whose_middle_height_band_projects_inside_its_domain
    X ex unit h wc F dp sec con (by rintro _ ⟨u,hu,rfl⟩ _;exact guard u hu)
  have error(u:normalReferencePlane (N p))(hu:u∈ball 0 R):
      |H (X (G.parameter u))-H (X p)-inner ℝ n (u:E3)|≤8*B*‖u‖^2:=by
    have data:=G.graph u hu
    change X (G.parameter u)=X p+(u:E3)+inner ℝ (X (G.parameter u)-X p) (N p) • N p at data
    have eq:H (X (G.parameter u))-H (X p)-inner ℝ n (u:E3)=inner ℝ (X (G.parameter u)-X p) (N p)*inner ℝ n (N p):=by
      change inner ℝ n (X (G.parameter u))-_ - _=_
      conv_lhs => lhs; lhs; rw [data,inner_add_right,inner_add_right,real_inner_smul_right]
      dsimp only [H]
      ring
    rw [eq,abs_mul]
    have cb:|inner ℝ n (N p)|≤1:=by simpa only [unit,unitN,one_mul] using abs_real_inner_le_norm n (N p)
    exact (mul_le_of_le_one_right (abs_nonneg _) cb).trans (G.height_bound emb reg orth Bp hu)
  have upper(u:normalReferencePlane (N p))(hu:u∈ball 0 R):inner ℝ n (u:E3)≤|H (X p)-h|+δ+8*B*‖u‖^2:=by
    by_contra! big
    have neg:-u∈ball (0:normalReferencePlane (N p)) R:=by simpa only [mem_ball_zero_iff,norm_neg] using hu
    have hi:=(abs_le.mp (error u hu)).1
    have lo:=(abs_le.mp (error (-u) neg)).2
    simp only [Submodule.coe_neg,inner_neg_right,norm_neg] at lo
    have base:=abs_le.mp (le_refl |H (X p)-h|)
    exact sep ⟨⟨G.parameter (-u),⟨-u,neg,rfl⟩,by linarith only [base.2,big,lo]⟩,
      ⟨G.parameter u,⟨u,hu,rfl⟩,by linarith only [base.1,big,hi]⟩⟩
  intro u hu
  have low:=upper (-u) (by simpa only [mem_ball_zero_iff,norm_neg] using hu)
  simp only [Submodule.coe_neg,inner_neg_right,norm_neg] at low
  exact abs_le.mpr ⟨by linarith only [low],upper u hu⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_shallow_material_section_bounds_every_tangential_height_slope_of_a_true_curvature_bounded_graph
