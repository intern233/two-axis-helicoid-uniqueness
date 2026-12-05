import TwoAxisHelicoid.PaperUniformLocalInverseSpeedOnAPhysicalBallGivesASingleContinuousMaterialInverseOnTheWholeSmallerProjectedDisk
import TwoAxisHelicoid.PaperOriginalTransverseProjectionProper
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace unitInterval
theorem every_material_seed_in_an_open_physical_region_of_uniformly_transverse_normals_has_a_true_projected_section_across_its_whole_buffer_disk
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {n:E3}(unit:‖n‖=1){Ω:Set E3}(op:IsOpen Ω){p:s.carrier}{r:ℝ}(rp:0<r):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let P:=concentrationPlaneProjection unit
    closedBall (X p) (4*r)⊆Ω →
    (∀q:s.carrier,X q∈Ω → 1/2≤|inner ℝ n (N (coordinateToEuclidean (s.position q)))|) →
    ∃F:ℂ→s.carrier,ContinuousOn F (ball (P (X p)) r) ∧ F (P (X p))=p ∧
      ∀z∈ball (P (X p)) r,X (F z)∈Ω ∧ P (X (F z))=z:=by
  intro X P buffer angle
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let G:=P ∘ X
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have cg:Continuous G:=P.continuous.comp emb.continuous
  let U:=X ⁻¹' Ω
  have ou:IsOpen U:=op.preimage emb.continuous
  obtain ⟨_,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have disks(q:s.carrier)(hq:q∈U):
      (∃b:OpenPartialHomeomorph s.carrier ℂ,q∈b.source ∧ EqOn G b b.source) ∧
      ∃d>0,∃D:PhysicalProjectionInverseDisk G X U 4 q d,∀ᶠ w in 𝓝 q,D.sectionMap (G w)=w:=by
    have chart:=scaled_original_surface_smooth_normal_chart s orth ap q
    have inv:=transverse_physical_chart_has_bounded_inverse X P (chartAt ℂ q) (mem_chart_source ℂ q) ou hq
      (C:=1+1/(1/2:ℝ)) (by norm_num) (chart.1.of_le (by simp)) chart.2.1
      (fun v=>uniform_transverse_tangent_projection_bound unit (nu q) (δ:=1/2) (by norm_num) (angle q hq) _ (chart.2.2 v))
    rw [show (1+1/(1/2:ℝ)+1)=4 by norm_num] at inv
    exact inv
  exact local_projection_inverse_speed_on_a_physical_ball_gives_one_continuous_section_on_the_entire_guarded_disk
    X emb.isProperMap G cg (local_homeomorph_on_open_domain ou (IsLocalHomeomorphOn.mk G U fun q h=>(disks q h).1)) p (by norm_num) rp
    (fun _ h=>buffer h) (fun q h=>(disks q h).2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_material_seed_in_an_open_physical_region_of_uniformly_transverse_normals_has_a_true_projected_section_across_its_whole_buffer_disk
