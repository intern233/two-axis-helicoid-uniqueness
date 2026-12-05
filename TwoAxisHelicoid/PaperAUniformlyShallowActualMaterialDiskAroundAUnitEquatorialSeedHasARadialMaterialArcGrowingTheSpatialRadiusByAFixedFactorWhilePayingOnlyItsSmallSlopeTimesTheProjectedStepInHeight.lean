import TwoAxisHelicoid.PaperAtEveryFarOriginalEquatorialSeedOneContinuousActualProjectedMaterialGraphOfFixedRelativeDiskRadiusAndArbitrarilySmallLipschitzHeightPassesThroughThatSameSeed
import TwoAxisHelicoid.PaperStrictPhysicalHeightOrderAtOneMarkPropagatesAcrossEveryConnectedParameterSetOfShallowTruePrimaryLiftsWithTheSamePlaneProjection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The arc stays on one actual material disk. At its endpoint the gain
in spatial radius is a fixed fraction, while the change of height costs
only the disk slope times the projected step. -/
theorem the_outward_projected_radial_segment_of_a_genuine_small_slope_material_disk_has_quantitative_radial_gain_and_pointwise_small_height_cost
    {M:Type*}[TopologicalSpace M](Y:M→E3)(p:M){m:E3}(unit:‖m‖=1){d ε:ℝ}
    (dp:0<d)(ds:d≤1/64)(ep:0<ε)(size:‖Y p‖=1)(low:|inner ℝ (Y p) m|≤d/16):
    let P:=concentrationPlaneProjection unit
    let H:=fun x:E3=>inner ℝ x m
    (∃F:ℂ→M,ContinuousOn F (ball (P (Y p)) d) ∧ F (P (Y p))=p ∧
      (∀z∈ball (P (Y p)) d,dist (Y (F z)) (Y p)<5*d ∧ P (Y (F z))=z) ∧
      ∀z∈ball (P (Y p)) d,∀w∈ball (P (Y p)) d,|H (Y (F z))-H (Y (F w))|≤ε*dist z w) →
    ∃γ:C(unitInterval,M),γ 0=p ∧
      (∀t:unitInterval,dist (Y (γ t)) (Y p)<5*d ∧ |H (Y (γ t))-H (Y p)|≤ε*d) ∧
      1+d/4≤‖Y (γ 1)‖ ∧ ‖Y (γ 1)‖≤2 := by
  intro P H graph
  obtain ⟨F,fc,through,onDisk,slope⟩:=graph
  let v:=P (Y p)
  have v1:‖v‖≤1:=(concentrationPlaneProjection_properties unit).2.2.1 (Y p) |>.trans_eq size
  have split:1≤‖v‖+|H (Y p)|:=by
    have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1
    calc 1=‖concentrationPlaneInclusion unit (P (Y p))+H (Y p) • m‖:=size.symm.trans (congrArg norm (dec (Y p)).symm)
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties unit).2.2.2,norm_smul,unit,mul_one,Real.norm_eq_abs])
  let line:=fun t:unitInterval=>v+(t:ℝ) • ((d/2) • v)
  have close(t:unitInterval):dist (line t) v≤d/2:=by
    change dist (v+(t:ℝ) • ((d/2) • v)) v≤d/2
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_of_nonneg t.property.1,Real.norm_of_nonneg (half_pos dp).le]
    exact (mul_le_of_le_one_left (mul_nonneg (half_pos dp).le (norm_nonneg _)) t.property.2).trans (mul_le_of_le_one_right (half_pos dp).le v1)
  have inside(t:unitInterval):line t∈ball v d:=mem_ball.mpr ((close t).trans_lt (half_lt_self dp))
  have lc:Continuous line:=by dsimp [line];fun_prop
  let γ:C(unitInterval,M):=⟨F ∘ line,fc.comp_continuous lc inside⟩
  have l0:line 0=v:=by simp [line]
  have l1:line 1=(1+d/2) • v:=by simp only [line,show ((1:unitInterval):ℝ)=1 from rfl,one_smul,add_smul,one_smul]
  refine ⟨γ,(show F (line 0)=p by rw [l0,through]),?_ ,?_,?_⟩
  · intro t
    have sl:=slope (line t) (inside t) v (mem_ball_self dp)
    rw [show F v=p from through] at sl
    exact ⟨(onDisk _ (inside t)).1,sl.trans (mul_le_mul_of_nonneg_left ((close t).trans (half_le_self dp.le)) ep.le)⟩
  · have proj:P (Y (γ 1))=line 1 := (onDisk _ (inside 1)).2
    have ub:‖P (Y (γ 1))‖≤‖Y (γ 1)‖ := (concentrationPlaneProjection_properties unit).2.2.1 _
    rw [proj,l1,norm_smul,Real.norm_of_nonneg (by positivity : 0≤1+d/2)] at ub
    have lower:1-d/16≤‖v‖:=by linarith only [split,low]
    have vd:=mul_le_mul_of_nonneg_left (show 3/4≤‖v‖ by linarith) (half_pos dp).le
    nlinarith only [ub,lower,vd,dp]
  · have tri:=dist_triangle (Y (γ 1)) (Y p) (0:E3)
    rw [dist_zero_right,dist_zero_right,size] at tri
    have near:dist (Y (γ 1)) (Y p)<5*d:=(onDisk _ (inside 1)).1
    linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_outward_projected_radial_segment_of_a_genuine_small_slope_material_disk_has_quantitative_radial_gain_and_pointwise_small_height_cost
