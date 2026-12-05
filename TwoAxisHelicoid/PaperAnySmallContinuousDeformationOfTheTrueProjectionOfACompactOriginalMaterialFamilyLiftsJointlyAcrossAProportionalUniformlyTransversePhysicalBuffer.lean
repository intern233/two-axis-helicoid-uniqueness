import TwoAxisHelicoid.PaperEveryMaterialSeedWhosePhysicalBufferHasNormalsTransverseToAnArbitraryFixedPlaneHasAnActualSectionAcrossTheEntireComparableProjectedDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval Manifold ContDiff
theorem any_continuous_deformation_of_true_projected_material_seeds_remaining_inside_their_uniform_transverse_buffer_disks_has_a_single_jointly_continuous_family_of_actual_original_lifts
    {K:Type*}[TopologicalSpace K](s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){m:E3}(unit:‖m‖=1){r:ℝ}(rp:0<r)(γ:C(K,s.carrier))(B:C(unitInterval×K,ℂ)):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    (∀k:K,B (0,k)=P (X (γ k))) →
    (∀t:unitInterval,∀k:K,dist (B (t,k)) (P (X (γ k)))<r) →
    (∀k:K,∀v:s.carrier,dist (X v) (X (γ k))<5*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    ∃F:C(unitInterval×K,s.carrier),(∀k:K,F (0,k)=γ k) ∧
      ∀t:unitInterval,∀k:K,P (X (F (t,k)))=B (t,k) ∧ dist (X (F (t,k))) (X (γ k))<5*r:=by
  intro X P start near angle
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let G:=P ∘ X
  let U:={p:s.carrier|1/4 < |inner ℝ m (N (coordinateToEuclidean (s.position p)))|}
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have ou:IsOpen U:=isOpen_lt continuous_const ((continuous_const.inner nc).abs)
  have loc:IsLocalHomeomorphOn G U:=by
    apply IsLocalHomeomorphOn.mk
    intro q hq
    have chart:=scaled_original_surface_smooth_normal_chart s orth ap q
    have inv:=transverse_physical_chart_has_bounded_inverse X P (chartAt ℂ q) (mem_chart_source ℂ q) ou hq
      (C:=1+1/(1/4:ℝ)) (by norm_num) (chart.1.of_le (by simp)) chart.2.1
      (fun v=>uniform_transverse_tangent_projection_bound unit (nu q) (δ:=1/4) (by norm_num) hq.le _ (chart.2.2 v))
    exact inv.1
  have disks(k:K):∃f:ℂ→s.carrier,ContinuousOn f (ball (P (X (γ k))) r) ∧ f (P (X (γ k)))=γ k ∧
      ∀z∈ball (P (X (γ k))) r,X (f z)∈ball (X (γ k)) (5*r) ∧ P (X (f z))=z:=by
    apply every_material_seed_in_an_open_physical_region_of_uniformly_transverse_normals_has_a_true_projected_section_across_its_whole_buffer_disk s normal ap unit isOpen_ball rp (closedBall_subset_ball (by linarith)) (fun q h=>angle k q (mem_ball.mp h))
  choose f cf center hit using disks
  have mu(t:unitInterval)(k:K):f k (B (t,k))∈U:=by
    have h:=angle k _ (mem_ball.mp (hit k _ (near t k)).1)
    exact lt_of_lt_of_le (by norm_num : (1/4:ℝ)<1/2) h
  let lift:=fun x:unitInterval×K=>(⟨f x.2 (B x),mu x.1 x.2⟩:U)
  have initial(k:K):(lift (0,k):s.carrier)=γ k:=by change f k (B (0,k))=γ k;rw [start,center]
  have base:Continuous (fun k:K=>lift (0,k)):=continuous_induced_rng.mpr (γ.continuous.congr fun k=>(initial k).symm)
  have cpath(k:K):Continuous (fun t:unitInterval=>lift (t,k)):=by
    apply continuous_induced_rng.mpr
    apply continuousOn_univ.mp
    exact (cf k).comp (B.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn (fun t _=>near t k)
  have eq:∀x:unitInterval×K,G (lift x)=B x:=fun x=>(hit x.2 _ (near x.1 x.2)).2
  have all:Continuous lift:=(local_homeomorph_on_open_domain ou loc).continuous_lift (T2Space.isSeparatedMap _) B (funext eq) base cpath
  refine ⟨⟨fun x=>(lift x:s.carrier),continuous_subtype_val.comp all⟩,initial,?_⟩
  intro t k
  exact ⟨eq (t,k),mem_ball.mp (hit k _ (near t k)).1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_continuous_deformation_of_true_projected_material_seeds_remaining_inside_their_uniform_transverse_buffer_disks_has_a_single_jointly_continuous_family_of_actual_original_lifts
