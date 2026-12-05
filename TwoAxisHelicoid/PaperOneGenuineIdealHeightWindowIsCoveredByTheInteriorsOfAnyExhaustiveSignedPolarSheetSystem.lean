import TwoAxisHelicoid.PaperSomeActualIdealWindowAvoidsTheRealProjectionAxisOnTheEntireDistantZeroHeightPlane
import TwoAxisHelicoid.PaperEveryOffAxisZeroHeightPointIsAnInteriorPolarPointOfOneOfTheTwoTrueHalfPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff unitInterval
/-- A complete family of middle sheets on the two polar sides must cover
every far zero-height point of an actual ideal window strictly inside a
parameter sheet. The mark, window and geometric cutoff precede any choice
of sheet enumeration or inner circle. -/
theorem any_exhaustive_signed_polar_family_covers_a_whole_far_actual_zero_height_window_by_its_strictly_interior_parameters
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3 → E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M)
    {m u:E3}(tag:(m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1))(mu:‖m‖=1)(un:‖u‖=1)(perp:inner ℝ m u=0)
    (P:E3→L[ℝ]ℂ)(pu:P u=1)(ker:∀v:E3,P v=0 ↔ v∈range (fun a:ℝ=>a • m))
    (β:C(unitInterval,E3))(geom:∀t,inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I))
    (iso:∀v,‖fixedNormalProjection m v‖=‖P v‖):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → 
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r) → 
    (∀K:Set M,IsCompact K → ∃t>r,∀z:ℂ,r<‖z‖ → ‖z‖<t → d.symm z∉K) → 
    ∃mark:RoundEndIdealCircle r,∃V∈𝓝 (mark:ℂ),∃L:ℝ,0<L ∧ ∀B:ℝ,∀{ι:Bool→Type*}
      (g:(b:Bool)→ι b→unitInterval×Ici B→M),
      (∀b:Bool,∀t:unitInterval,∀ρ:Ici B,∀p:M,inner ℝ m (p:E3)=0→
        fixedNormalProjection m (p:E3)=(if b then -((ρ:ℝ) • β t) else (ρ:ℝ) • β t)→∃i,g b i (t,ρ)=p)→
      ∀p:M,d p∈V→max L B<‖(p:E3)‖→inner ℝ m (p:E3)=0→
        ∃(b:Bool)(i:ι b)(t:unitInterval)(ρ:Ici B),0<(t:ℝ) ∧ (t:ℝ)<1 ∧ B<(ρ:ℝ) ∧ g b i (t,ρ)=p:=by
  let _:=S
  intro d r R rp rR atlas core target atR cofinal
  obtain ⟨z,V,vz,L,lp,avoid⟩:=some_actual_ideal_window_excludes_all_far_real_axis_projections_of_the_central_physical_plane
    hm normal hS ax az tag mu un perp P pu ker d rp rR atlas core target atR cofinal
  refine ⟨z,V,vz,L,lp,?_⟩
  intro B ι g cover p win far zeroH
  have l:L<‖(p:E3)‖:=(le_max_left _ _).trans_lt far
  have big:B<‖(p:E3)‖:=(le_max_right _ _).trans_lt far
  let ρ:Ici B:=⟨‖(p:E3)‖,big.le⟩
  have fix:fixedNormalProjection m (p:E3)=(p:E3):=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,show inner ℝ (p:E3) m=0 by rw [real_inner_comm];exact zeroH,zero_smul,sub_zero]
  obtain ⟨t,ltT,gtT,side⟩:=any_off_axis_central_plane_point_has_a_genuine_interior_polar_parameter_on_its_signed_physical_half_plane
    P iso β geom (p:E3) zeroH (avoid p win l.le zeroH)
  rcases side with h|h
  · obtain ⟨i,hi⟩:=cover false t ρ p zeroH (fix.trans h.2)
    exact ⟨false,i,t,ρ,ltT,gtT,big,hi⟩
  · obtain ⟨i,hi⟩:=cover true t ρ p zeroH (fix.trans h.2)
    exact ⟨true,i,t,ρ,ltT,gtT,big,hi⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_exhaustive_signed_polar_family_covers_a_whole_far_actual_zero_height_window_by_its_strictly_interior_parameters
