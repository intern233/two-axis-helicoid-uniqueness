import TwoAxisHelicoid.PaperActualBlowupPairsGiveLargeAnchoredMultigraphsAlongTheSameMaterialSheet
import TwoAxisHelicoid.CM4LemmaII21
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem connected_material_component_lifts_to_any_containing_subdomain
    {M:Type*}[TopologicalSpace M]{S V:Set M}{p q:M}(pin:p∈S)
    (inside:connectedComponentIn S p ⊆ V)(hit:q∈connectedComponentIn S p):
    (⟨q,inside hit⟩:V)∈connectedComponentIn ((Subtype.val:V→M) ⁻¹' S) ⟨p,inside (mem_connectedComponentIn pin)⟩:=by
  let C:=connectedComponentIn S p
  let F:C→V:=fun w=>⟨w.1,inside w.2⟩
  let _ : PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have cf:Continuous F:=continuous_subtype_val.subtype_mk _
  have pre:=isPreconnected_range cf
  exact pre.subset_connectedComponentIn (mem_range_self (f:=F) ⟨p,mem_connectedComponentIn pin⟩)
    (by rintro _ ⟨u,rfl⟩;change (u:M)∈S;exact connectedComponentIn_subset S p u.2) (mem_range_self (f:=F) ⟨q,hit⟩)

/-- CM IV II.2.1 on a genuine sphere-cut component in the original
carrier. Local curvature is assumed only on paths from its marked center.
The physical enclosing disk may be arbitrarily larger than the test ball. -/
theorem thin_slab_intrinsic_curvature_controls_each_original_connected_subball
    {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M][PreconnectedSpace M]
    {Y:M→Fin 3→ℝ}{V:Set M}{r β:ℝ}(d:ThinSlabVerticalDisk M Y V r β)(p:M)(pin:p∈V)
    {K R:ℝ}(kp:0<K)(rp:0<R)
    (room:dist (coordinateToEuclidean (Y p)) 0+cm4LemmaII21Radius K R+4*cm4LemmaII21StabRadius R+1<2*r)
    (cur:∀q:M,HasShortPhysicalPath (coordinateToEuclidean ∘ Y) p q (cm4LemmaII21Radius K R+1)→surfaceCurvatureScale Y q≤K):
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
  have bounded(w:V₀)(close:riemannianEDistOf g pp w≤ENNReal.ofReal C):surfaceCurvatureScale (fun v:V₀=>Y v.1) w≤K:=
    (curvEq w).trans_le (cur w.1 (reach w close))
  have chord:=cm4_lemma_II_2_1_chord_arc g emb sm metric reg minim conform home nc nu orth pp kp rp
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
  exact ⟨extract v cp (by linarith) near,(curvEq v).symm.trans_le (bounded v near.le)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_material_component_lifts_to_any_containing_subdomain
#print axioms TwoAxisHelicoid.Paper.thin_slab_intrinsic_curvature_controls_each_original_connected_subball

