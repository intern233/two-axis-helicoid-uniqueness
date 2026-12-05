import TwoAxisHelicoid.PaperSecondaryBlowdownCentralPuncturedPlaneAndDownwardSingularCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- An unrestricted properly embedded minimal punctured torus either has
uniform access to the genus core or it has a genuine raw blowdown whose
positive regular leaves are full parallel planes, whose central leaf is the
plane punctured only at the origin, and whose singular locus lies in a
strict downward cone. Detached material marks approach every central point. -/
theorem original_core_connectivity_or_punctured_central_plane_and_downward_singular_cone
    (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(n:E3)(a:ℕ→ℝ),‖n‖=1 ∧ (∀k,0<a k) ∧ Tendsto a atTop (𝓝 0) ∧ ∃B:OneSidedCentralRawBlowdown s a n,
        (∃σ>0,∀z∈B.P,inner ℝ z n≤ -σ*‖z‖) ∧
        B.P∩{z:E3|inner ℝ z n=0}={0} ∧
        (∀x:E3,x≠0→inner ℝ x n=0→x∈B.L\B.P ∧ B.atlas.leaf x={y:E3|inner ℝ y n=0}\{0}) ∧
        (∀x:E3,inner ℝ x n=0→∀A ρ:ℝ,0<ρ→∀ᶠ k:ℕ in atTop,let Y:=fun w=>a k • X w
          ∃q:s.carrier,dist (Y q) x<ρ ∧ q∉connectedComponentIn (Y ⁻¹' ball 0 A) core):=by
  intro X
  rcases original_core_connectivity_or_one_sided_central_material_blowdown s core with yes|⟨n,b,unit,bp,shr,collapse,detached,_,curv⟩
  · exact Or.inl yes
  right
  obtain ⟨f,inc,⟨B⟩⟩:=extract_one_sided_central_raw_blowdown s core b bp shr unit collapse detached curv
  obtain ⟨cone,slice,plane⟩:=B.singular_cone_and_entire_punctured_central_leaf (shr.comp inc.tendsto_atTop)
  exact ⟨n,b ∘ f,unit,(fun k=>bp _),shr.comp inc.tendsto_atTop,B,cone,slice,plane,
    fun x z A ρ rp=>inc.tendsto_atTop.eventually (detached x z A ρ rp)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_punctured_central_plane_and_downward_singular_cone
