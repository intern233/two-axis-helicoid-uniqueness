import TwoAxisHelicoid.PaperTwoDistinctEndsOfOneLineSeparateRoundWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Manifold ContDiff Topology
/-- Either single genuine axis already cuts a deep terminal collar between
two full open angular windows. This applies independently to both axes of
the original surface in the very same prescribed conformal chart. -/
theorem both_actual_axes_individually_separate_round_ideal_windows
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) →
    (∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K) →
    RoundEndLineSeparatesAngularWindows d r ((Subtype.val:M→E3) ⁻¹' x1Axis) ∧
      RoundEndLineSeparatesAngularWindows d r ((Subtype.val:M→E3) ⁻¹' x3Axis):=by
  let _:=S
  intro d r R rp rr atlas core target atR escape
  obtain ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,nx,nz,_⟩:=
    actual_two_axes_four_distinct_ideal_endpoints hm normal hS ax az d rp rr atlas core target atR escape
  obtain ⟨f,g,_,_,_,_,xf,zg,_⟩:=paper_induced_schwarz hm hS normal.continuous normal.unit ax az
  obtain ⟨X',Z',cx,cz,px',pz',_,xHi,zHi,xLo,zLo,_⟩:=actual_two_axis_proper_parameter_rays ax az f g xf zg
  have ex:X'=X:=funext fun t=>Subtype.ext ((px' t).trans (px t).symm)
  have ez:Z'=Z:=funext fun t=>Subtype.ext ((pz' t).trans (pz t).symm)
  subst X';subst Z'
  have near:d.source∈cocompact M:=by simpa using core.compl_mem_cocompact
  have sep (Γ:ℝ→M)(cg:Continuous Γ)(endsPos:Tendsto Γ atTop (cocompact M))
      (endsNeg:Tendsto (fun t=>Γ (-t)) atTop (cocompact M)) (u v:RoundEndIdealCircle r)
      (diff:u≠v)(lp:Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (u:ℂ))) (hp:Tendsto (d ∘ Γ) atTop (𝓝 (v:ℂ))):
      RoundEndLineSeparatesAngularWindows d r (range Γ):=by
    have lo:Tendsto Γ atBot (cocompact M):=by simpa [Function.comp_def] using endsNeg.comp tendsto_neg_atBot_atTop
    have low:Tendsto (d ∘ Γ) atBot (𝓝 (u:ℂ)):=by simpa [Function.comp_def] using lp.comp tendsto_neg_atBot_atTop
    exact single_material_line_with_two_round_endpoints_separates_windows d rp target Γ cg (lo near) (endsPos near) u v diff low hp
  have xSet:range X=(Subtype.val:M→E3) ⁻¹' x1Axis:=by
    ext y
    constructor
    · rintro ⟨t,rfl⟩;exact ⟨t,(px t).symm⟩
    · rintro ⟨t,eq⟩;exact ⟨t,Subtype.ext ((px t).trans eq)⟩
  have zSet:range Z=(Subtype.val:M→E3) ⁻¹' x3Axis:=by
    ext y
    constructor
    · rintro ⟨t,rfl⟩;exact ⟨t,(pz t).symm⟩
    · rintro ⟨t,eq⟩;exact ⟨t,Subtype.ext ((pz t).trans eq)⟩
  rw [←xSet,←zSet]
  exact ⟨sep X cx xHi xLo xn xp nx.symm lxn lxp,sep Z cz zHi zLo zn zp nz.symm lzn lzp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_actual_axes_individually_separate_round_ideal_windows
