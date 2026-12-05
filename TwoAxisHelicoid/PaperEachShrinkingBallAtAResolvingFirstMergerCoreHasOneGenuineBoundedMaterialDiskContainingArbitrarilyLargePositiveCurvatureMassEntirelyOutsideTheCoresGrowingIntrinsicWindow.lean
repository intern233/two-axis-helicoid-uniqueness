import TwoAxisHelicoid.PaperArbitrarilyLargeOriginalGaussianCurvatureMassInEveryShrinkingSecondaryBallStaysOnMaterialJoinedToItsOneSidedCoreInsideThatBallButBeyondItsEntireGrowingIntrinsicWindow
import TwoAxisHelicoid.PaperDilationCenteredDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem in_every_prescribed_secondary_ball_about_a_resolving_core_one_true_original_sphere_cut_disk_contains_arbitrarily_large_positive_curvature_mass_strictly_above_and_outside_its_designated_growing_intrinsic_window
    {s:PaperSurface}{a r S:ℕ→ℝ}{l:Filter ℕ}(ap:∀i,0<a i)(az:Tendsto a l (𝓝 0))(rp:∀i,0<r i)(rz:Tendsto r l (𝓝 0))
    {n w:E3}(nz:w≠0){p:ℕ→s.carrier}{C e ε:ℝ}(cp:0<C)(ep:0<e)(rows:HasConfinedEscapingPositiveCurvatureBalls s a l n p S r C e ε):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    Tendsto (fun i=>X i (p i)) l (𝓝 w) →
    ∀R>0,∀H:ℝ,∀ᶠ i in l,∃T∈Ioo (4*(R*r i)) (5*(R*r i)),
      let V:=connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) T) (p i)
      p i∈V ∧ ThinSlabVerticalDisk s.carrier (fun z=>a i • s.position z-a i • s.position (p i)) V (T/2) 2 ∧
      ∃K⊆V,IsCompact K ∧ (∀z∈K,(∃β:Path (p i) z,∀u:unitInterval,β u∈V ∧ dist (X i (β u)) (X i (p i))<R*r i) ∧
        0 < inner ℝ n (X i z-X i (p i)) ∧ (S i)⁻¹ < inner ℝ (X i z) n ∧ ¬HasShortPhysicalPath (X i) (p i) z (S i) ∧
        ENNReal.ofReal (S i/a i)≤riemannianEDistOf g (p i) z) ∧ H≤∫ z in K,-2*surfaceGaussianCurvature g z ∂μ:=by
  intro X g μ ow R Rpos H
  obtain ⟨B,_,cut⟩:=paper_dilated_centered_disks s
  have room:Tendsto (fun i=>a i*B+5*(R*r i)) l (𝓝 0):=by simpa only [mul_zero,zero_mul,add_zero] using (az.mul_const B).add ((rz.const_mul R).const_mul 5)
  have mass:= each_spatial_ball_of_any_fixed_secondary_radius_about_the_one_sided_core_contains_arbitrarily_large_compact_original_curvature_mass_joined_to_that_core_inside_the_ball_and_outside_its_entire_growing_intrinsic_window s ap rp cp ep rows R Rpos H
  filter_upwards [mass,room.eventually_lt ow.norm (norm_pos_iff.mpr nz)] with i ⟨K,kc,esc,large⟩ far
  obtain ⟨T,ib,pin,disk,_⟩:=cut (a i) (ap i) (R*r i) (mul_pos Rpos (rp i)) (p i) far.le
  let V:=connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) T) (p i)
  have pathIn{z:s.carrier}(β:Path (p i) z)(hold:∀u:unitInterval,dist (X i (β u)) (X i (p i))<R*r i):∀u:unitInterval,β u∈V:=by
    have sub:range β⊆(X i) ⁻¹' ball (X i (p i)) T:=by
      rintro _ ⟨u,rfl⟩
      apply mem_ball.mpr
      exact (hold u).trans (by linarith only [ib.1,mul_pos Rpos (rp i)])
    have connected:IsPreconnected (range β):=isPreconnected_range β.continuous
    have all:=connected.subset_connectedComponentIn (show p i∈range β from ⟨0,β.source⟩) sub
    exact fun u=>all (mem_range_self u)
  refine ⟨T,ib,pin,disk,K,?_,kc,?_,large⟩
  · intro z kz
    obtain ⟨β,hold⟩:=(esc z kz).1
    exact β.target ▸ pathIn β hold 1
  · intro z kz
    obtain ⟨⟨β,hold⟩,rest⟩:=esc z kz
    exact ⟨⟨β,fun u=>⟨pathIn β hold u,hold u⟩⟩,rest⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_prescribed_secondary_ball_about_a_resolving_core_one_true_original_sphere_cut_disk_contains_arbitrarily_large_positive_curvature_mass_strictly_above_and_outside_its_designated_growing_intrinsic_window
