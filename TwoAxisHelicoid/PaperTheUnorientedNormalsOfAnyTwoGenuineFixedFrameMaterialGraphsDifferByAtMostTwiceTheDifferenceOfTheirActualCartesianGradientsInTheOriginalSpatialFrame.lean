import TwoAxisHelicoid.PaperAtEveryTruePhysicalRadiusInAnyTrackedFixedFrameAnnulusTheActualNormalDeterminedCartesianSlopesOfAllShallowOriginalMaterialSamplesHaveArbitrarilySmallDiameterIndependentOfTheFrameTolerance
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.Retraction.Normalization
import TwoAxisHelicoid.PaperPreconnectedNormalSignChoice

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- Quantitative inverse readout: unit spatial normals are recovered up to
their independent signs, without any slope smallness assumption. -/
theorem the_true_unoriented_unit_normals_of_any_two_genuine_material_graphs_in_one_fixed_plane_differ_by_at_most_twice_their_actual_cartesian_slope_difference
    {m n n':E3}(mu:‖m‖=1)(nu:‖n‖=1)(nu':‖n'‖=1){p q:ℂ}
    (one:concentrationPlaneProjection mu n=(-(inner ℝ n m)) • p)
    (two:concentrationPlaneProjection mu n'=(-(inner ℝ n' m)) • q):
    coreNormalDistance n n'≤2*‖p-q‖:=by
  let J:=concentrationPlaneInclusion mu
  let v:=fun z:ℂ=>m-J z
  have lower(z:ℂ):1≤‖v z‖:=by
    have flat:inner ℝ (J z) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates mu) z).property
    have h:inner ℝ (v z) m=1:=by dsimp only [v];rw [inner_sub_left,flat,sub_zero,real_inner_self_eq_norm_sq,mu,one_pow]
    have cs:=abs_real_inner_le_norm (v z) m;simpa only [h,abs_one,mu,mul_one] using cs
  have direction(x:E3)(z:ℂ)(xu:‖x‖=1)(eq:concentrationPlaneProjection mu x=(-(inner ℝ x m)) • z):
      x=NormedSpace.normalize (v z) ∨ x= -NormedSpace.normalize (v z):=by
    let A:=inner ℝ x m
    have split:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 x
    have repr:x=A • v z:=by
      rw [eq,map_smul,neg_smul] at split
      change x=A • (m-J z);rw [smul_sub]
      exact split.symm.trans (by change -(A • J z)+A • m=A • m-A • J z;abel)
    have norm:|A| * ‖v z‖=1:=by simpa only [norm_smul,Real.norm_eq_abs] using (congrArg Norm.norm repr).symm.trans xu
    have pos:0<‖v z‖:=zero_lt_one.trans_le (lower z)
    have size:|A|=‖v z‖⁻¹:=by rw [←one_div];exact (eq_div_iff pos.ne').mpr norm
    rcases le_or_gt 0 A with ap|an
    · left;rw [abs_of_nonneg ap] at size;rw [repr,size];rfl
    · right;rw [abs_of_neg an] at size
      have neg:A= -(‖v z‖⁻¹):=by linarith only [size]
      rw [repr,neg,neg_smul];rfl
  have delta:‖v p-v q‖=‖p-q‖:=by
    change ‖(m-J p)-(m-J q)‖=_
    rw [show (m-J p)-(m-J q)=-(J (p-q)) by rw [map_sub];abel,norm_neg,(concentrationPlaneProjection_properties mu).2.2.2]
  have lip:=DifferentialGeometry.Analysis.normalize_dist_le (V:=E3) zero_lt_one (lower p) (lower q)
  rw [dist_eq_norm,dist_eq_norm,div_one,delta] at lip
  rcases direction n p nu one with a|a <;> rcases direction n' q nu' two with b|b
  · exact (min_le_left _ _).trans (by rw [a,b];exact lip)
  · exact (min_le_right _ _).trans (by rw [a,b,←sub_eq_add_neg];exact lip)
  · exact (min_le_right _ _).trans (by rw [a,b,show -NormedSpace.normalize (v p)+NormedSpace.normalize (v q)= -(NormedSpace.normalize (v p)-NormedSpace.normalize (v q)) by abel,norm_neg];exact lip)
  · exact (min_le_left _ _).trans (by rw [a,b,show -NormedSpace.normalize (v p)- -NormedSpace.normalize (v q)= -(NormedSpace.normalize (v p)-NormedSpace.normalize (v q)) by abel,norm_neg];exact lip)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_unoriented_unit_normals_of_any_two_genuine_material_graphs_in_one_fixed_plane_differ_by_at_most_twice_their_actual_cartesian_slope_difference
