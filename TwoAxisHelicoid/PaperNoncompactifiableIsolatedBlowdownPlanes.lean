import TwoAxisHelicoid.PaperSingleBlowdownShellConformalEnd
import TwoAxisHelicoid.PaperActualIsolatedDoublePlane
import TwoAxisHelicoid.PaperDoublePlaneFromAllRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold
theorem raw_every_blowdown_sphere_singular_or_double_of_no_conformal_fill
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∀r:ℝ,0<r→∃x:E3,‖x‖=r ∧ (x∈P ∨ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L x):=by
  intro r rp
  apply singular_or_double_on_exact_sphere_from_thin_shells finer A.closedS A.closedL r
  intro δ dp
  let t:ℝ:=1+δ/r
  have tp:1<t:=by dsimp [t];linarith [div_pos dp rp]
  obtain ⟨y,lo,hi,d⟩:=raw_every_blowdown_shell_singular_or_double_of_no_conformal_fill s hs normal hS no
    finer shrinks A regular hits outside r t rp tp
  have eq:t*r=r+δ:=by dsimp [t];field_simp
  exact ⟨y,lo,eq ▸ hi,d.imp_right And.right⟩

theorem raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,‖n‖=1 ∧
      (∀y,HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L y →
        A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ P) ∧
      ∀y:E3,inner ℝ y n=0→y∉P→HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L y:=by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  apply regular_double_points_at_all_radii_give_full_plane_under_flatness finer A iso regular hits outside _ nc un orth
  · intro r rp
    obtain ⟨y,yr,d⟩:=raw_every_blowdown_sphere_singular_or_double_of_no_conformal_fill s hs normal hS no finer shrinks A regular hits outside r rp
    exact ⟨y,yr,d.resolve_left (fun h=>by have yz:y=0:=iso h;simpa [yz] using (yr ▸ rp:0<‖y‖))⟩
  · intro y dy
    let p:IntrinsicBlowdownLeaf A y:=⟨y,A.mem_leaf_self y⟩
    exact A.single_singular_limit_actual_double_leaf_planar nc un orth finer regular hits outside dy.1 p dy 0
      (fun _ h=>iso h.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin
