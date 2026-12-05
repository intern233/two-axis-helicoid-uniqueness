import TwoAxisHelicoid.PaperRoundEndSectorSingleComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology Manifold ContDiff
/-- Every angle other than one of the four true material axis ends
has a full angular neighborhood in just one of the original surface's
components cut along its two axes. -/
theorem actual_two_axis_ideal_sectors_in_single_components
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) →
    (∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K) →
    ∃(X Z:ℝ→M)(xp xn zp zn:RoundEndIdealCircle r),
      (∀t,(X t:E3)=coordinateToEuclidean ![t,0,0]) ∧ (∀t,(Z t:E3)=coordinateToEuclidean ![0,0,t]) ∧
      Tendsto (d ∘ X) atTop (𝓝 (xp:ℂ)) ∧ Tendsto (fun t=>d (X (-t))) atTop (𝓝 (xn:ℂ)) ∧
      Tendsto (d ∘ Z) atTop (𝓝 (zp:ℂ)) ∧ Tendsto (fun t=>d (Z (-t))) atTop (𝓝 (zn:ℂ)) ∧
      xp≠xn ∧ zp≠zn ∧ xp≠zp ∧ xp≠zn ∧ xn≠zp ∧ xn≠zn ∧
      ∀u:RoundEndIdealCircle r,u≠xp → u≠xn → u≠zp → u≠zn →
      ∃q∈{q:M|(q:E3)∉x1Axis∪x3Axis},∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (u:ℂ),
        d.symm z∈connectedComponentIn {q:M|(q:E3)∉x1Axis∪x3Axis} q:=by
  let _:=S
  intro d r R rp rr atlas core target atR escape
  obtain ⟨X,Z,xp,xn,zp,zn,physX,physZ,lp,ln,mp,mn,sep1,sep2,sep3,sep4,sep5,sep6⟩:=
    actual_two_axes_four_distinct_ideal_endpoints hm normal hS ax az d rp rr atlas core target atR escape
  have moveX:Continuous X:=by
    apply continuous_induced_rng.mpr
    change Continuous (fun t=>(X t:E3))
    simp_rw [physX]
    exact coordinateToEuclidean.continuous.comp (continuous_pi fun i=>by fin_cases i <;> fun_prop)
  have moveZ:Continuous Z:=by
    apply continuous_induced_rng.mpr
    change Continuous (fun t=>(Z t:E3))
    simp_rw [physZ]
    exact coordinateToEuclidean.continuous.comp (continuous_pi fun i=>by fin_cases i <;> fun_prop)
  refine ⟨X,Z,xp,xn,zp,zn,physX,physZ,lp,ln,mp,mn,sep1,sep2,sep3,sep4,sep5,sep6,?_⟩
  intro u u1 u2 u3 u4
  apply round_end_sector_has_one_material_component d rp rr target u
  have offX:=ideal_sector_away_from_two_ends_avoids_line d rr target escape X moveX xp xn u lp ln u1 u2
  have offZ:=ideal_sector_away_from_two_ends_avoids_line d rr target escape Z moveZ zp zn u mp mn u3 u4
  filter_upwards [offX,offZ] with z hx hz
  rintro (⟨t,eq⟩|⟨t,eq⟩)
  · exact hx ⟨t,Subtype.ext ((physX t).trans eq)⟩
  · exact hz ⟨t,Subtype.ext ((physZ t).trans eq)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_two_axis_ideal_sectors_in_single_components
