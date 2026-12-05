import TwoAxisHelicoid.PaperEachIdealJointGaussFiberCoversTheWholeTrueEquator
import TwoAxisHelicoid.PaperIdealJointFiberHasOnlyPolarEquatorialNormals
import TwoAxisHelicoid.PaperUnconditionalOriginalTwoAxisEquatorialEstimates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- For the specified common physical pole m, every single ideal material
angle contains every equatorial direction in its joint direction/Gauss
fiber. The Gauss fiber there is nonempty and admits only the genuine
normals m and -m. This holds also at the distinguished ends of the true lines. -/
theorem every_ideal_angle_has_every_horizontal_direction_and_only_polar_actual_normals
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (m:E3)(all:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0):
    ∀w:RoundEndIdealCircle r,∀x:E3,‖x‖=1 → inner ℝ x m=0 →
      (∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N) ∧
      ∀b:E3,(x,b)∈idealJointSpatialGaussCluster d w N → b=m ∨ b= -m:=by
  have allScales:HasRegularCentralBlowdownEquator s m:=by
    intro a pos sh
    obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
    have shrink:=sh.comp inc.tendsto_atTop
    have flat:=all (a ∘ k) shrink finer A org blow reg hits outside
    exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,flat,
      two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hS no horizontal vertical finer shrink A blow reg hits outside flat⟩
  let seq:=fun i:ℕ=>1/((i:ℝ)+1)
  have pos(i:ℕ):0<seq i:=by dsimp [seq];positivity
  have sh:Tendsto seq atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s seq pos sh
  have shr:=sh.comp inc.tendsto_atTop
  have flat:=all (seq ∘ k) shr finer A org blow reg hits outside
  have horiz:=every_ideal_angle_carries_the_entire_unit_equator_in_its_joint_Gauss_fiber s hs normal hS j jp d rp rr atlas
    target cofinal core rad finer shr A org blow reg hits outside flat
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  intro w x xn zero
  refine ⟨horiz w x xn zero,?_⟩
  intro b mem
  apply equatorial_spatial_members_of_an_ideal_joint_cluster_have_polar_normals s j jp d rr target w cofinal mem zero
  intro X η ep
  obtain ⟨δ,dp,B,bp,control⟩:=regular_equator_on_all_scales_gives_original_normal_and_curvature_cone s un orth allScales ep
  exact ⟨δ,dp,B,bp,fun q far low=>(control q far low).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_ideal_angle_has_every_horizontal_direction_and_only_polar_actual_normals
