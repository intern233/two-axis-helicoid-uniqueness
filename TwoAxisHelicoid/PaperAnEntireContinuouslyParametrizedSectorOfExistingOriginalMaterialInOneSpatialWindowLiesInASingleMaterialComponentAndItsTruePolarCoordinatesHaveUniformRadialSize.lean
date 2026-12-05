import TwoAxisHelicoid.PaperEveryCalibratedTrueCMBandWithMoreThanOneIntermediateOriginalSheetHasBothADeepNorthernAndADeepSouthernMaterialPointOnOnePrescribedSphericalShellOfItsSameDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem a_continuously_parametrized_sector_of_existing_original_material_in_one_spatial_window_lies_in_the_same_material_component_as_every_one_of_its_points
    {M A:Type*}[TopologicalSpace M][TopologicalSpace A][PreconnectedSpace A]
    {Y:M→Fin 3→ℝ}(emb:IsEmbedding Y)(φ:A→Fin 3→ℝ)(cont:Continuous φ){O:Set M}
    (sample:∀x:A,∃q∈O,Y q=φ x){x y:A}{p q:M}(start:Y p=φ x)(term:Y q=φ y):
    q∈connectedComponentIn O p:=by
  classical
  choose g inside eq using sample
  have c:Continuous g:=emb.isInducing.continuous_iff.mpr (cont.congr (fun t=>(eq t).symm))
  have all:range g⊆O:=by rintro _ ⟨v,rfl⟩;exact inside v
  have sp:p∈range g:=⟨x,emb.injective ((eq x).trans start.symm)⟩
  have ep:q∈range g:=⟨y,emb.injective ((eq y).trans term.symm)⟩
  exact (isPreconnected_range c).subset_connectedComponentIn sp all ep
theorem the_physical_norm_of_a_true_polar_band_point_is_at_most_its_nonnegative_radius_plus_its_absolute_height
    (r φ h:ℝ)(rp:0≤r):‖coordinateToEuclidean (otherHalfBandMap (r,φ,h))‖≤r+|h|:=by
  let x:=coordinateToEuclidean (otherHalfBandMap (r,φ,h))
  have sq:=EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at sq
  change ‖x‖^2=(r*Real.cos φ)^2+(r*Real.sin φ)^2+h^2 at sq
  have id:‖x‖^2=r^2+h^2:=by nlinarith only [sq,congrArg (fun v:ℝ=>r^2*v) (Real.cos_sq_add_sin_sq φ)]
  change ‖x‖≤r+|h|
  nlinarith only [id,sq_abs h,mul_nonneg rp (abs_nonneg h),norm_nonneg x,abs_nonneg h,rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuously_parametrized_sector_of_existing_original_material_in_one_spatial_window_lies_in_the_same_material_component_as_every_one_of_its_points
#print axioms TwoAxisHelicoid.Paper.the_physical_norm_of_a_true_polar_band_point_is_at_most_its_nonnegative_radius_plus_its_absolute_height
