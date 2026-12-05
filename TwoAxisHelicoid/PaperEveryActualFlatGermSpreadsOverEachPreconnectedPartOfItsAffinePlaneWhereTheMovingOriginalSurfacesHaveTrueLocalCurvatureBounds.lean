import TwoAxisHelicoid.PaperOneTrueSpatialCurvatureWindowOfTheMovingOriginalMaterialYieldsUniformCommonFilterMinimalLimitDisksWithOneRadiusAndPhysicalChordConstantsAtAllItsMarks
import TwoAxisHelicoid.PaperOneFlatGermOnAnEntireRegularHorizontalLevelOfATranslatedOriginalZoomForcesGenuineFlatMinimalGermsAtEverySpatialPointOfTheSamePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Propagation on a connected portion of a level also applies to a
punctured plane or to an inclined plane cut out by a regular region. -/
theorem one_true_planar_germ_propagates_through_every_preconnected_portion_of_its_affine_plane_where_the_translated_original_material_has_local_curvature_bounds
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(bp:∀i,0<b i)
    {n:E3}(un:‖n‖=1)(h:ℝ)(P:Set E3)(cv:IsPreconnected P)(cop:∀z∈P,inner ℝ n z=h):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    (∀x∈P,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (Y i p)) x<R → surfaceCurvatureScale (Y i) p≤B) →
    ∀{x:E3},x∈P → HasCenteredOriginalFlatGerm s q b l n h x →
      ∀y∈P,HasCenteredOriginalFlatGerm s q b l n h y := by
  intro Y reg x start seed
  obtain ⟨δ,dp,dr,make⟩:=one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
  have charts(a:E3)(ha:a∈P):∃ε>0,∃d>0,∀y∈ball a ε,
      HasCenteredOriginalFlatGerm s q b l n h y →
      ∃Q:CenteredOriginalLimitDisk s q b l,coordinateToEuclidean (Q.position 0)=y ∧
        ∃r>0,r<Q.radius ∧ InjOn Q.position (ball 0 r) ∧
          ∀z∈sphere (0:ℂ) r,d≤dist (coordinateToEuclidean (Q.position z)) y:=by
    obtain ⟨R,rp,B,bound⟩:=reg a ha
    obtain ⟨μ,mp,applyWindow⟩:=make (R/4) (by positivity) B
    refine ⟨R/4,by positivity,μ⁻¹*(δ/4),by positivity,?_⟩
    intro y ya germ
    obtain ⟨p,pv⟩:=any_genuine_flat_germ_of_the_translated_original_sequence_has_a_marked_physical_sequence_converging_to_its_exact_spatial_point germ
    change Tendsto (fun i=>coordinateToEuclidean (Y i (p i))) (l:Filter ℕ) (𝓝 y) at pv
    have cc:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv y)):=by
      simpa only [Function.comp_def,surfaceCartesian_toEuclidean] using (surfaceCartesianEquiv.continuous.tendsto y).comp pv
    have window:∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀z:s.carrier,dist (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i)))<R/4 → surfaceCurvatureScale (Y i) z≤B:=by
      filter_upwards [bound,Metric.tendsto_nhds.mp pv (R/4) (by positivity)] with i good near
      refine ⟨bp i,fun z hz=>good z ?_⟩
      have side:dist y a<R/4:=mem_ball.mp ya
      linarith only [dist_triangle (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i))) a,
        dist_triangle (coordinateToEuclidean (Y i (p i))) y a,near,side,hz,rp]
    obtain ⟨Q,radius,zero,chord,_⟩:=applyWindow s l q p b cc window
    have center:coordinateToEuclidean (Q.position 0)=y:=zero ▸ surfaceEuclidean_toCartesian y
    refine ⟨Q,center,δ,dp,by rwa [radius],?_,?_⟩
    · intro u hu v hv eq
      have lo:=(chord u (ball_subset_closedBall hu) v (ball_subset_closedBall hv)).1
      rw [eq,dist_self] at lo
      by_contra ne
      exact (mul_pos (inv_pos.mpr mp) (div_pos (dist_pos.mpr ne) (by norm_num))).not_ge lo
    · intro z hz
      have lo:=(chord z (sphere_subset_closedBall hz) 0 (mem_closedBall_self dp.le)).1
      rw [mem_sphere.mp hz,center] at lo
      exact lo
  let _ : PreconnectedSpace P:=isPreconnected_iff_preconnectedSpace.mp cv
  let G:Set P:={z|HasCenteredOriginalFlatGerm s q b l n h z.val}
  have extend(x:P):∃ε>0,∃d>0,∀y:P,dist y x<ε→y∈G→∀z:P,dist z y<d→z∈G:=by
    obtain ⟨ε,ep,d,dp,use⟩:=charts x x.property
    refine ⟨ε,ep,d,dp,?_⟩
    intro y near germ z close
    obtain ⟨Q,atY,r,rp,rd,inj,rim⟩:=use y near germ
    have g:HasCenteredOriginalFlatGerm s q b l n h (coordinateToEuclidean (Q.position 0)):=atY ▸ germ
    exact Q.a_genuine_flat_germ_extends_to_every_coplanar_point_inside_its_true_rim_chord bp un rp rd dp inj
      (by simpa only [atY] using rim) g z (cop z z.property) (atY ▸ close)
  have opened:IsOpen G:=Metric.isOpen_iff.mpr (by
    intro y inside
    obtain ⟨ε,ep,d,dp,grow⟩:=extend y
    exact ⟨d,dp,fun z near=>grow y (by simpa only [dist_self] using ep) inside z near⟩)
  have closed:IsClosed G:=isClosed_of_closure_subset (by
    intro z inCl
    obtain ⟨ε,ep,d,dp,grow⟩:=extend z
    obtain ⟨y,inside,near⟩:=Metric.mem_closure_iff.mp inCl (min ε d) (lt_min ep dp)
    exact grow y ((dist_comm y z).trans_lt (near.trans_le (min_le_left _ _))) inside z (near.trans_le (min_le_right _ _)))
  have full:G=univ:=(show IsClopen G from ⟨closed,opened⟩).eq_univ ⟨⟨x,start⟩,seed⟩
  exact fun y hy=>show (⟨y,hy⟩:P)∈G from full ▸ mem_univ _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_true_planar_germ_propagates_through_every_preconnected_portion_of_its_affine_plane_where_the_translated_original_material_has_local_curvature_bounds
