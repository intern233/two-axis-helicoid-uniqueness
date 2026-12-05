import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology Manifold ContDiff
/-- For an original two-axis torus which does not fill with its induced
complex structure, the four physical straight rays end at four distinct
ideal points in a genuine finite-modulus annular coordinate. -/
theorem raw_nonfillable_four_straight_axis_endpoints
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    letI:=S
    ∃(d:OpenPartialHomeomorph M ℂ)(r R:ℝ),0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) ∧
      (∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K) ∧
      ∃(X Z:ℝ→M)(xp xn zp zn:RoundEndIdealCircle r),
        (∀t,(X t:E3)=coordinateToEuclidean ![t,0,0]) ∧ (∀t,(Z t:E3)=coordinateToEuclidean ![0,0,t]) ∧
        Tendsto (d ∘ X) atTop (𝓝 (xp:ℂ)) ∧ Tendsto (fun t=>d (X (-t))) atTop (𝓝 (xn:ℂ)) ∧
        Tendsto (d ∘ Z) atTop (𝓝 (zp:ℂ)) ∧ Tendsto (fun t=>d (Z (-t))) atTop (𝓝 (zn:ℂ)) ∧
        xp≠xn ∧ zp≠zn ∧ xp≠zp ∧ xp≠zn ∧ xn≠zp ∧ xn≠zn:=by
  let _:=S
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,escape⟩:=raw_nonfillable_surface_has_finite_modulus_collar hm hS no
  exact ⟨d,r,R,rp,rr,atlas,core,target,atR,escape,
    actual_two_axes_four_distinct_ideal_endpoints hm normal hS ax az d rp rr atlas core target atR escape⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_four_straight_axis_endpoints
