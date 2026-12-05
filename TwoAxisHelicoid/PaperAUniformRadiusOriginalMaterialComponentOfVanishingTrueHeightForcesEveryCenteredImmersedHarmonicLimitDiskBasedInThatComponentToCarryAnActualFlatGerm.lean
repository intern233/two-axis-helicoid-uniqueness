import TwoAxisHelicoid.PaperActualCenteredMinimalLimitChartsHaveUniformlyControlledOriginalRadialArcsInEverySpatialNeighborhood
import TwoAxisHelicoid.PaperAPlanarGermOrLocalHeightExtremumOfOneTranslatedOriginalLimitDiskPropagatesOverEveryActualMinimalDiskMeetingItAtTheSamePoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Radial curves of a common-index limit chart stay in the specified
component. Collapse of its true heights therefore produces a genuine
horizontal open limit patch, with no assumption on variation between
other components meeting that same spatial ball. -/
theorem vanishing_height_on_a_fixed_radius_original_material_component_through_the_centers_of_a_genuine_limit_disk_gives_a_flat_germ_at_the_exact_limit_point
    {s:PaperSurface}{p v:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s p b l)
    (bp:∀i,0<b i)(center:∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=v i)(n x:E3){r:ℝ}(rp:0<r):
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    (∀ε>0,∀ᶠ i in (l:Filter ℕ),∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (v i)) r) (v i),|inner ℝ (Z i q-x) n|<ε) →
    HasCenteredOriginalFlatGerm s p b l n (inner ℝ n x) (coordinateToEuclidean (Q.position 0)) := by
  intro Y Z thin
  let y:=coordinateToEuclidean (Q.position 0)
  have reach:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 y):=by
    have cv:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (mem_ball_self Q.positive))
    exact cv.congr' (center.mono (fun i eq=>congrArg (Z i) eq))
  obtain ⟨d,K,dp,dr,_,arcs⟩:=Q.recentered_original_radial_subpaths_in_ball (R:=r/3) (by positivity)
  refine ⟨Q,0,mem_ball_self Q.positive,rfl,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) dp] with z hz
  have connected:∀ᶠ i in (l:Filter ℕ),Q.parameter i z∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (v i)) r) (v i):=by
    filter_upwards [arcs,center,Metric.tendsto_nhds.mp reach (r/3) (by positivity)] with i arc atzero near
    let emb:IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)).isEmbedding
    let path:=fun t:ℝ=>Q.parameter i (t • z)
    have ct:ContinuousOn path (Icc (0:ℝ) 1):=fun t ht=>(emb.isInducing.continuousAt_iff.mpr (arc z hz t ht).2.1.continuousAt).continuousWithinAt
    have pc:=isPreconnected_Icc.image path ct
    apply pc.subset_connectedComponentIn ⟨0,left_mem_Icc.mpr zero_le_one,by simp only [path,zero_smul,atzero]⟩ _ ⟨1,right_mem_Icc.mpr zero_le_one,by simp only [path,one_smul]⟩
    rintro _ ⟨t,ht,rfl⟩
    have one:dist (Z i (path t)) y<r/3:=(arc z hz t ht).1
    change dist (Z i (path t)) (Z i (v i))<r
    linarith only [dist_triangle (Z i (path t)) y (Z i (v i)),dist_comm y (Z i (v i)),near,one,rp]
  have zv:Tendsto (fun i=>Z i (Q.parameter i z)) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (Q.position z))):=
    coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (ball_subset_ball dr.le hz))
  have proj:Tendsto (fun i=>inner ℝ (Z i (Q.parameter i z)-x) n) (l:Filter ℕ) (𝓝 (inner ℝ (coordinateToEuclidean (Q.position z)-x) n)):=(zv.sub tendsto_const_nhds).inner tendsto_const_nhds
  have zero:Tendsto (fun i=>inner ℝ (Z i (Q.parameter i z)-x) n) (l:Filter ℕ) (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [thin ε ep,connected] with i good hit
    simpa only [dist_zero_right,Real.norm_eq_abs] using good _ hit
  have eq:=tendsto_nhds_unique proj zero
  rw [inner_sub_left,sub_eq_zero] at eq
  simpa only [real_inner_comm n] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vanishing_height_on_a_fixed_radius_original_material_component_through_the_centers_of_a_genuine_limit_disk_gives_a_flat_germ_at_the_exact_limit_point
