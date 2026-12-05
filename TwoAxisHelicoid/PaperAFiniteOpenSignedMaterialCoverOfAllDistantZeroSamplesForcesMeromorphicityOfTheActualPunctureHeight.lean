import TwoAxisHelicoid.PaperFiniteValenceOrFiniteSignedPlanarCoverageOnASingleLevelDetectsMeromorphicExtension
import TwoAxisHelicoid.PaperAllContinuousInjectiveCoordinatesOfTheTrueOpenPolarStripPreserveItsFiniteNodalCounts
import TwoAxisHelicoid.PaperAllLargeProjectedMaterialRadiiAreInsideEverySpecifiedOriginalRoundCollar
import TwoAxisHelicoid.ComplexEndOnePointCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval

/-- A genuine physical height in an actual filled puncture chart is
meromorphic if all its distant zero samples are covered by the open
interiors of finitely many actual material charts, with finite signed
nodal counts in each. -/
theorem a_full_far_zero_level_cover_by_genuine_finite_nodal_material_charts_forces_a_meromorphic_filled_height
    {M:Set E3}(closedM:IsClosed M)(E:PuncturedComplexEnd M)(H:ℂ→ℂ)(h:M→ℝ)
    {t:ℝ}(tp:0<t)(tr:t≤E.radius)(an:AnalyticOnNhd ℂ H {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (actual:∀z:ℂ,0<‖z‖→‖z‖<t→(H z).re=h (E.coord.symm z))
    {B:ℝ}{ι:Type*}[Finite ι](g:ι→C(unitInterval×Ici B,M)):
    let W:=openMaterialPolarStrip B
    (∀i,InjOn (g i) W)→(∀i w,w∈W→ g i w∈E.coord.source ∧ 0<‖E.coord (g i w)‖ ∧ ‖E.coord (g i w)‖<t)→
    (∀i,let plus:={w|0<h (g i w)}∩W;let minus:={w|h (g i w)<0}∩W;
      (connectedComponentIn plus '' plus).Finite ∧ (connectedComponentIn minus '' minus).Finite)→
    (∀p:M,B<‖(p:E3)‖→h p=0→∃i,p∈(g i) '' W)→MeromorphicAt H 0:=by
  intro W inj loc counts cover
  let K: Set M:=(Subtype.val:M→E3) ⁻¹' closedBall 0 B
  have comp:IsCompact K:=closedM.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  have far:∀ᶠ z in 𝓝[≠] (0:ℂ),B<‖(E.coord.symm z:E3)‖:=by
    filter_upwards [E.from_zero.eventually comp.compl_mem_cocompact] with z hz
    exact lt_of_not_ge (fun low=>hz (mem_closedBall_zero_iff.mpr low))
  obtain ⟨d,dp,dnear⟩:=Metric.mem_nhdsWithin_iff.mp far
  obtain ⟨φ,_,imageφ,finite,embeds⟩:=each_polar_strip_has_a_plane_parametrization_transporting_its_actual_nodal_counts_and_all_continuous_injective_complex_coordinates B
  let f:=fun i:ι=>E.coord ∘ g i ∘ φ
  have inφ(w:Schoenflies.Plane):φ w∈W:=by change φ w∈openMaterialPolarStrip B;rw [←imageφ];exact mem_range_self w
  have realH(i:ι)(w:Schoenflies.Plane):(H (f i w)).re=h (g i (φ w)):=by
    obtain ⟨src,p,n⟩:=loc i _ (inφ w)
    exact (actual _ p n).trans (congrArg h (E.coord.left_inv src))
  apply finite_signed_planar_coverage_of_one_real_level_gives_meromorphic_extension_at_a_puncture tp dp H an 0 f
  · intro i
    apply embeds (E.coord ∘ g i)
    · exact fun w hw=>(E.coord.continuousAt (loc i w hw).1).comp_continuousWithinAt (g i).continuous.continuousAt.continuousWithinAt
    · exact fun w hw v hv eq=>inj i hw hv (E.coord.injOn (loc i w hw).1 (loc i v hv).1 eq)
  · rintro i _ ⟨w,rfl⟩
    exact (loc i _ (inφ w)).2
  · intro i
    simp only [realH]
    exact finite {w|0<h (g i w)} (counts i).1
  · intro i
    simp only [realH]
    exact finite {w|h (g i w)<0} (counts i).2
  · intro z zp small zero
    have zt:‖z‖<t:=small.trans_le (min_le_left _ _)
    have zd:‖z‖<d:=small.trans_le (min_le_right _ _)
    have nz:z≠0:=norm_pos_iff.mp zp
    have tar:z∈E.coord.target:=E.mem_target_of_ball_ne (mem_ball_zero_iff.mpr (zt.trans_le tr)) nz
    have high:=dnear (show z∈ball (0:ℂ) d ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr zd,nz⟩)
    obtain ⟨i,w,win,eq⟩:=cover (E.coord.symm z) high ((actual z zp zt).symm.trans zero)
    obtain ⟨u,ue⟩:=show w∈range φ by rwa [imageφ]
    exact ⟨i,u,show E.coord (g i (φ u))=z by rw [ue,eq,E.coord.right_inv tar]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_full_far_zero_level_cover_by_genuine_finite_nodal_material_charts_forces_a_meromorphic_filled_height
