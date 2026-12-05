import TwoAxisHelicoid.PaperJointExteriorRadialTransportOnAnySinglePhysicalNonflatPrimaryLeafPreservesEveryEqualityAndEveryStrictHeightOrderOfItsOriginalFibersAtAllRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) → ∀f g:C(T,E3),
    (∀t,f t∈D.atlas.leaf x ∧ g t∈D.atlas.leaf x ∧ P (f t)=P (g t) ∧ B<‖f t‖ ∧ |h (f t)|<d*‖f t‖) →
    ∀t u:T,h (f t)<h (g t) → h (f u)<h (g u):=by
  intro P h
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨B,bp,d,dp,uni⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=T) D flat normal P split
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf f g all t u lt
  have hf:Continuous (fun v=>h (f v)):=f.continuous.inner continuous_const
  have hg:Continuous (fun v=>h (g v)):=g.continuous.inner continuous_const
  by_contra! ge
  obtain ⟨v,eq⟩:=intermediate_value_univ₂ hf hg lt.le ge
  have same:f v=g v:=by calc
    f v=concentrationPlaneInclusion flat.1 (P (f v))+h (f v) • n:=(dec _).symm
    _ = _:=by rw [(all v).2.2.1,eq];exact dec _
  exact lt.ne (congrArg h (uni x xr nf f g (fun v=>(all v).1) (fun v=>(all v).2.1) (fun v=>(all v).2.2.2) (fun v=>(all v).2.2.1) v same t))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone
