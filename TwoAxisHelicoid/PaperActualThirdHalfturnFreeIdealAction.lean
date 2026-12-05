import TwoAxisHelicoid.PaperThirdIdealRotationHasNoFixedPoint
import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
import TwoAxisHelicoid.PaperAxialHalfturnArcs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff
/-- The third physical half-turn acts without an ideal fixed point on the
same true positive-modulus collar, also on arbitrary escaping samples. -/
theorem actual_third_halfturn_moves_every_round_ideal_label
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) →
    (∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K) →
    ∃(h:M≃ₜM)(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r),
      (∀q,(h q:E3)=halfTurnY_E3 (q:E3)) ∧ (∀u,B u≠u) ∧
      ∀(l:Filter ℕ)(γ:ℕ→M),Tendsto γ l (cocompact M) → ∀u:RoundEndIdealCircle r,
        Tendsto (d ∘ γ) l (𝓝 (u:ℂ)) → Tendsto (d ∘ h ∘ γ) l (𝓝 (B u:ℂ)):=by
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
  have fset:=round_reflection_with_nontrivial_action_finite_fixed rp F Fi fn
  have gset:=round_reflection_with_nontrivial_action_finite_fixed rp G Gi gn
  obtain ⟨xp,xfix,xlim⟩:=reflected_proper_material_ray_has_one_ideal_endpoint d f core target atR F fset lf X xc fx (fun t=>(action t).1)
  obtain ⟨zp,zfix,zlim⟩:=reflected_proper_material_ray_has_one_ideal_endpoint d g core target atR G gset lg Z zc fz (fun t=>(action t).2.2.1)
  refine ⟨g.trans f,G.trans F,?_,?_,?_⟩
  · intro q
    apply WithLp.ofLp_injective
    change WithLp.ofLp (f (g q):E3)=halfTurnY (WithLp.ofLp (q:E3))
    rw [xf,zg]
    ext i;fin_cases i <;> simp [halfTurnY,halfTurnX,halfTurnZ]
  · exact product_of_distinct_commuting_ideal_reflections_has_no_fixed_point rp F G Fi Gi fn gn different cm xfix zfix
  · intro l γ far u read
    have inner:=round_collar_action_carries_material_limit d g core target G lg γ far u read
    exact round_collar_action_carries_material_limit d f core target F lf (g ∘ γ)
      (g.isClosedEmbedding.tendsto_cocompact.comp far) (G u) inner
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_third_halfturn_moves_every_round_ideal_label
