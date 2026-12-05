import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- One positive height-curvature product gives a successor on an actual short path.
Its entire intrinsic window of the prescribed radius in its own curvature units is
above the chosen height and has curvature at most twice the successor's curvature. -/
theorem a_single_material_point_with_large_positive_height_curvature_product_gives_an_accessible_full_intrinsic_double_curvature_ball_above_that_height
    {M:Type*}[TopologicalSpace M]{X:M→E3}(embedded:IsClosedEmbedding X){κ:M→ℝ}(continuous:Continuous κ)
    (v:M){R H:ℝ}(rp:0<R){n:E3}(unit:‖n‖=1)(vp:0<κ v)
    (room:4*R<(inner ℝ (X v) n-H)*κ v):
    ∃q:M,κ v≤κ q ∧ HasShortPhysicalPath X v q (2*R/κ v) ∧
      H+(inner ℝ (X v) n-H)/2< inner ℝ (X q) n ∧
      ∀w:M,HasShortPhysicalPath X q w (R/κ q) → H< inner ℝ (X w) n ∧ κ w≤2*κ q:=by
  obtain ⟨q,le,short,cap⟩:=curvature_doubling_in_arbitrary_intrinsic_physical_units X embedded.isProperMap κ continuous v rp vp
  have qp:=vp.trans_le le
  have disp(a b:M):|inner ℝ (X a) n-inner ℝ (X b) n|≤dist (X a) (X b):=by
    simpa only [inner_sub_left,unit,mul_one,dist_eq_norm] using abs_real_inner_le_norm (X a-X b) n
  have move:=abs_le.mp ((disp q v).trans short.dist_le)
  have budget:2*R/κ v<(inner ℝ (X v) n-H)/2:=(div_lt_iff₀ vp).mpr (by linarith only [room])
  have gain:H+(inner ℝ (X v) n-H)/2< inner ℝ (X q) n:=by linarith only [move.1,budget]
  refine ⟨q,le,short,gain,?_⟩
  intro w path
  have cost:R/κ q≤2*R/κ v:=(div_le_div_of_nonneg_left rp.le vp le).trans ((div_le_div_iff_of_pos_right vp).mpr (by linarith))
  have diff:=abs_le.mp ((disp w q).trans path.dist_le)
  exact ⟨by linarith only [gain,diff.1,cost,budget],cap w path⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_material_point_with_large_positive_height_curvature_product_gives_an_accessible_full_intrinsic_double_curvature_ball_above_that_height

