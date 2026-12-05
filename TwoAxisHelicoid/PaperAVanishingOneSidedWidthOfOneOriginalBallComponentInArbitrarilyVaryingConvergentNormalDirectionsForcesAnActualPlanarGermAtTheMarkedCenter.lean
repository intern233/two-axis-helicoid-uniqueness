import TwoAxisHelicoid.PaperEveryTrueSecondaryLimitDiskIsOneEntireSingularHorizontalLevelOrStaysInASingleRegularHeightGapAndCrossesBothSidesOfEveryAffinePlaneThroughEachOfItsValues
import TwoAxisHelicoid.PaperActualCenteredMinimalLimitChartsHaveUniformlyControlledOriginalRadialArcsInEverySpatialNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- One-sided directional collapse already suffices. The tested directions,
supporting affine planes, original centers and tolerance may all move. Only the
true connected component in the prescribed fixed-radius ball is tested. -/
theorem the_vanishing_one_sided_width_of_an_actual_moving_material_component_forces_a_flat_germ_in_the_limiting_direction
    {s:PaperSurface}{p v:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s p b l)
    (bp:∀i,0<b i)(center:∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=v i)
    {m:ℕ→E3}{n:E3}(dir:Tendsto m (l:Filter ℕ) (𝓝 n))
    {δ:ℕ→ℝ}(dz:Tendsto δ (l:Filter ℕ) (𝓝 0)){r:ℝ}(rp:0<r):
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let x:=coordinateToEuclidean (Q.position 0)
    (∀ᶠ i in (l:Filter ℕ),∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (v i)) r) (v i),
      inner ℝ (m i) (Z i q-Z i (v i)) ≤ δ i) →
    HasCenteredOriginalFlatGerm s p b l n (inner ℝ n x) x := by
  intro Y Z x side
  have at0:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have reach:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 x):=by
    have cv:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at at0)
    exact cv.congr' (center.mono (fun i eq=>congrArg (Z i) eq))
  obtain ⟨d,_,dp,dr,_,arcs⟩:=Q.recentered_original_radial_subpaths_in_ball (R:=r/3) (by positivity)
  apply Q.a_local_height_extremum_gives_an_actual_planar_germ n at0
  apply Or.inr
  filter_upwards [ball_mem_nhds (0:ℂ) dp] with z hz
  have hit:∀ᶠ i in (l:Filter ℕ),Q.parameter i z∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (v i)) r) (v i):=by
    filter_upwards [arcs,center,Metric.tendsto_nhds.mp reach (r/3) (by positivity)] with i arc atzero near
    let emb:IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)).isEmbedding
    let path:=fun t:ℝ=>Q.parameter i (t • z)
    have ct:ContinuousOn path (Icc (0:ℝ) 1):=fun t ht=>(emb.isInducing.continuousAt_iff.mpr (arc z hz t ht).2.1.continuousAt).continuousWithinAt
    apply (isPreconnected_Icc.image path ct).subset_connectedComponentIn ⟨0,left_mem_Icc.mpr zero_le_one,by simp only [path,zero_smul,atzero]⟩ _ ⟨1,right_mem_Icc.mpr zero_le_one,by simp only [path,one_smul]⟩
    rintro _ ⟨t,ht,rfl⟩
    have one:dist (Z i (path t)) x<r/3:=(arc z hz t ht).1
    change dist (Z i (path t)) (Z i (v i))<r
    linarith only [dist_triangle (Z i (path t)) x (Z i (v i)),dist_comm x (Z i (v i)),near,one,rp]
  have zv:Tendsto (fun i=>Z i (Q.parameter i z)) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (Q.position z))):=
    coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (ball_subset_ball dr.le hz))
  have proj:Tendsto (fun i=>inner ℝ (m i) (Z i (Q.parameter i z)-Z i (v i))) (l:Filter ℕ) (𝓝 (inner ℝ n (coordinateToEuclidean (Q.position z)-x))):=dir.inner (zv.sub reach)
  have cap:inner ℝ n (coordinateToEuclidean (Q.position z)-x)≤0:=le_of_tendsto_of_tendsto proj dz (side.and hit |>.mono (fun i h=>h.1 _ h.2))
  rw [inner_sub_right,sub_nonpos] at cap
  exact cap
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_vanishing_one_sided_width_of_an_actual_moving_material_component_forces_a_flat_germ_in_the_limiting_direction
