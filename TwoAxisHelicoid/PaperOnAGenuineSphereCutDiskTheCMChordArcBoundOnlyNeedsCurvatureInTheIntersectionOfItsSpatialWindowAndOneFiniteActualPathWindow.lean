import TwoAxisHelicoid.PaperCMFourLemmaTwoOneOnlyUsesCurvatureOnTheIntersectionOfTheFixedSpatialWindowAndItsFiniteIntrinsicPackingWindow
import TwoAxisHelicoid.PaperIntrinsicCurvatureControlsTheEntireOriginalCutDiskAtAnyFixedSpatialRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem thin_slab_curvature_control_on_the_intersection_of_a_fixed_spatial_window_and_a_finite_true_path_window_gives_short_paths_in_the_smaller_component
    {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M][PreconnectedSpace M]
    {Y:M→Fin 3→ℝ}{V:Set M}{r β:ℝ}(d:ThinSlabVerticalDisk M Y V r β)(p:M)(pin:p∈V)
    {K R:ℝ}(kp:0<K)(rp:0<R)
    (room:dist (coordinateToEuclidean (Y p)) 0+cm4LemmaII21Radius K R+4*cm4LemmaII21StabRadius R+1<2*r)
    (cur:∀q:M,HasShortPhysicalPath (coordinateToEuclidean ∘ Y) p q (cm4LemmaII21Radius K R+1)→dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p))≤R+2*cm4LemmaII21StabRadius R→surfaceCurvatureScale Y q≤K):
    let X:=coordinateToEuclidean ∘ Y
    ∀q∈connectedComponentIn (V∩X ⁻¹' ball (X p) R) p,
      HasShortPhysicalPath X p q (cm4LemmaII21Radius K R) ∧ surfaceCurvatureScale Y q≤K:=by
  intro X
  let V₀:TopologicalSpace.Opens M:=⟨V,d.openV⟩
  obtain ⟨home,S,N,cm,rm,sigma,pre,two,g,emb,sm,metric,reg,minim,conform,nc,nu,orth,curvEq,closed,comp,ed⟩:=
    thin_slab_conformal_disk_structure d
  let _ : ChartedSpace ℂ V₀:=S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω V₀:=cm
  let _ : IsManifold 𝓘(ℝ,ℂ) ∞ V₀:=rm
  let _ : SigmaCompactSpace V₀:=sigma
  let _ : PreconnectedSpace V₀:=pre
  let _ : T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀):=two
  let pp:V₀:=⟨p,pin⟩
  let C:=cm4LemmaII21Radius K R
  let B:=cm4LemmaII21StabRadius R
  have cp:0<C:=cm4LemmaII21Radius_pos K rp
  have bp:0<B:=cm4LemmaII21StabRadius_pos rp
  have boundary:dist (X p) 0+C+4*B+1<2*r:=room
  have window:dist (X p) 0+(C+1)<2*r:=by linarith
  have extract(w:V₀){b:ℝ}(bpos:0<b)(fits:dist (X p) 0+b<2*r)(close:riemannianEDistOf g pp w<ENNReal.ofReal b):
      HasShortPhysicalPath X p w.1 b:=
    thin_slab_intrinsic_distance_gives_a_short_original_physical_path d bpos ((ed pp bpos fits w).mp close)
  have reach(w:V₀)(close:riemannianEDistOf g pp w≤ENNReal.ofReal C):HasShortPhysicalPath X p w.1 (C+1):=
    extract w (by linarith) window (close.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith:0<C+1)).mpr (by linarith)))
  have bounded(w:V₀)(inside:riemannianEDistOf g pp w≤ENNReal.ofReal C)(close:dist (X w.1) (X p)≤R+2*cm4LemmaII21StabRadius R):surfaceCurvatureScale (fun v:V₀=>Y v.1) w≤K:=
    (curvEq w).trans_le (cur w.1 (reach w inside) close)
  have chord:=cm4_chord_arc_with_curvature_control_only_on_the_intersection_of_the_spatial_and_intrinsic_packing_windows g emb sm metric reg minim conform home nc nu orth pp kp rp
    (comp pp cp.le (by change dist (X p) 0+C<2*r;linarith))
    (fun w close=>closed w (mul_nonneg (by norm_num) bp.le) (by
      have h:dist (X w.1) (X p)≤C+1:=(reach w close).dist_le
      change dist (X w.1) 0+2*(2*B)<2*r
      linarith [dist_triangle (X w.1) (X p) 0])) bounded
  intro q hit
  let W:=V∩X ⁻¹' ball (X p) R
  have sub:connectedComponentIn W p⊆V:=(connectedComponentIn_subset _ _).trans inter_subset_left
  have lift:=connected_material_component_lifts_to_any_containing_subdomain (show p∈W from ⟨pin,mem_ball_self rp⟩) sub hit
  let v:V₀:=⟨q,sub hit⟩
  have member:v∈connectedComponentIn ((fun w:V₀=>X w.1) ⁻¹' ball (X p) R) pp:=
    connectedComponentIn_mono pp (show (Subtype.val:V₀→M) ⁻¹' W ⊆ (fun w:V₀=>X w.1) ⁻¹' ball (X p) R from fun _ h=>h.2) lift
  have near:=chord v member
  have hx:=mem_ball.mp (connectedComponentIn_subset W p hit).2
  exact ⟨extract v cp (by linarith) near,cur _ (reach v near.le) (by change dist (X q) (X p)≤R+2*B;linarith only [hx,bp])⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.thin_slab_curvature_control_on_the_intersection_of_a_fixed_spatial_window_and_a_finite_true_path_window_gives_short_paths_in_the_smaller_component
