import TwoAxisHelicoid.PaperActualProperStraightAxisRays
import TwoAxisHelicoid.PaperDistinctCommutingIdealCircleReflections
import TwoAxisHelicoid.PaperIdealCircleDeterminesReflectionGerms
import TwoAxisHelicoid.PaperRawUnfillableTwoAxisIdealReflections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff
/-- The two orthogonal straight axes determine four distinct ideal
directions on any actual positive-modulus end chart. Both signs of
each physical axis converge, with no subsequence choices. -/
theorem actual_two_axes_four_distinct_ideal_endpoints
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
      xp≠xn ∧ zp≠zn ∧ xp≠zp ∧ xp≠zn ∧ xn≠zp ∧ xn≠zn:=by
  let _:=S
  intro d r R rp rr atlas core target atR escape
  obtain ⟨f,g,af,ag,fi,gi,xf,zg,comm⟩:=paper_induced_schwarz hm hS normal.continuous normal.unit ax az
  obtain ⟨F,Fi,lf⟩:=round_end_reflection_ideal_homeomorph d f af fi rp rr atlas core target atR escape
  obtain ⟨G,Gi,lg⟩:=round_end_reflection_ideal_homeomorph d g ag gi rp rr atlas core target atR escape
  have fn:=antiholomorphic_end_ideal_action_nontrivial d f af rp rr atlas core target escape F lf
  have gn:=antiholomorphic_end_ideal_action_nontrivial d g ag rp rr atlas core target escape G lg
  obtain ⟨X,Z,xc,zc,xPhys,zPhys,action,fx,fz,fmx,fmz,diff⟩:=actual_two_axis_proper_parameter_rays ax az f g xf zg
  have different:(F:RoundEndIdealCircle r→RoundEndIdealCircle r)≠G:=by
    intro same
    have lG:∀p:RoundEndIdealCircle r,Tendsto (d ∘ g ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (F p:ℂ)):=by
      intro p;rw [congrFun same p];exact lg p
    have eq:=equal_ideal_actions_force_equal_antiholomorphic_end_germs d f g af ag rp rr atlas core target atR escape F lf lG
    obtain ⟨t,atT,pt⟩:=((fx.eventually eq).and (eventually_gt_atTop (0:ℝ))).exists
    exact diff t pt.ne' ((action t).1.symm.trans (atT.trans (action t).2.1))
  have cm:=round_ideal_actions_commute d f g rp core target escape F G lf lg comm
  have dis:=commuting_nontrivial_ideal_reflections_have_disjoint_fixed_points rp F G Fi Gi fn gn different cm
  have fset:=round_reflection_with_nontrivial_action_finite_fixed rp F Fi fn
  have gset:=round_reflection_with_nontrivial_action_finite_fixed rp G Gi gn
  obtain ⟨xp,xfix,xlim⟩:=reflected_proper_material_ray_has_one_ideal_endpoint d f core target atR F fset lf X xc fx (fun t=>(action t).1)
  obtain ⟨xn,xnfix,xnlim⟩:=reflected_proper_material_ray_has_one_ideal_endpoint d f core target atR F fset lf
    (fun t=>X (-t)) (xc.comp continuous_neg) fmx (fun t=>(action (-t)).1)
  obtain ⟨zp,zfix,zlim⟩:=reflected_proper_material_ray_has_one_ideal_endpoint d g core target atR G gset lg Z zc fz (fun t=>(action t).2.2.1)
  obtain ⟨zn,znfix,znlim⟩:=reflected_proper_material_ray_has_one_ideal_endpoint d g core target atR G gset lg
    (fun t=>Z (-t)) (zc.comp continuous_neg) fmz (fun t=>(action (-t)).2.2.1)
  have separate{u v:RoundEndIdealCircle r}(fx:F u=u)(gx:G v=v):u≠v:=by
    rintro rfl
    exact Set.disjoint_left.mp dis fx gx
  have sX:G xp=xn:=by
    have image:=round_collar_action_carries_material_limit d g core target G lg X fx xp xlim
    exact Subtype.ext (tendsto_nhds_unique (image.congr' (.of_forall fun t=>congrArg d (action t).2.1)) xnlim)
  have sZ:F zp=zn:=by
    have image:=round_collar_action_carries_material_limit d f core target F lf Z fz zp zlim
    exact Subtype.ext (tendsto_nhds_unique (image.congr' (.of_forall fun t=>congrArg d (action t).2.2.2)) znlim)
  refine ⟨X,Z,xp,xn,zp,zn,xPhys,zPhys,xlim,xnlim,zlim,znlim,?_,?_,separate xfix zfix,separate xfix znfix,separate xnfix zfix,separate xnfix znfix⟩
  · intro eq;exact Set.disjoint_left.mp dis xfix (sX.trans eq.symm)
  · intro eq;exact Set.disjoint_left.mp dis (sZ.trans eq.symm) zfix
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_two_axes_four_distinct_ideal_endpoints

