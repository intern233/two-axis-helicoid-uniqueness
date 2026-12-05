import TwoAxisHelicoid.PaperOneSequenceOfRegularPhysicalSpheresWithUniformWithinComponentConnectingLengthForcesThePrescribedConformalFilling
import TwoAxisHelicoid.PaperOneLocallyPlanarShellOfAGenuineUnmarkedBlowdownBoundsEveryMaterialSphereComponentByFortyInTheSameRegularShell
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal unitInterval

/-- Flat support on one physical annulus of one unmarked blowdown is enough
to fill the given oriented material complex structure analytically. -/
theorem paper_construction_2_9_part_2_of_one_central_planar_shell_of_a_single_genuine_unmarked_blowdown
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    {n:E3}(un:‖n‖=1)(plane:∀x∈L,1/3<‖x‖→‖x‖<3→inner ℝ x n=0):
    letI:=T
    ∃T':ChartedSpace ℂ (OnePoint M),letI:=T'
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M) := by
  let K:Set E3:={x|1/2≤‖x‖ ∧ ‖x‖≤2}
  have ck:IsCompact K:=(isCompact_closedBall (0:E3) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun x (h:x∈K)=>mem_closedBall_zero_iff.mpr h.2)
  have off(x:E3)(h:x∈K):x≠0:=by
    intro hx
    have lo:=h.1
    rw [hx,norm_zero] at lo
    norm_num at lo
  obtain ⟨reg,paths⟩:=one_planar_shell_of_a_genuine_blowdown_gives_bounded_actual_paths_on_every_material_sphere_component
    s finer shrinks A blowup regular hits outside un plane
  apply paper_construction_2_9_part_2_from_frequently_bounded_within_component_connecting_length_on_one_regular_family_of_spheres
    s hs normal hT A.positive (shrinks.mono_left finer) ck off (B:=40)
  · intro x hx
    obtain ⟨V,hV,B,hB⟩:=reg x hx
    exact ⟨V,hV,B,hB.filter_mono finer⟩
  · apply (paths.mono ?_).frequently
    intro i h Z p q hp _ hq
    exact h p hp q hq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_one_central_planar_shell_of_a_single_genuine_unmarked_blowdown
