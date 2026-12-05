import TwoAxisHelicoid.PaperMovingScalarObservationsWithFlatPatchLimitsSaturateAnyPhysicalLeafClosure
import TwoAxisHelicoid.PaperFlatUnorientedNormalsAnnihilateTheOriginalConjugateHeightDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- A material label locally constant off one compact core and one closed
scale-invariant spatial obstacle retains each of its limits throughout the
closure of every blowdown leaf disjoint from that obstacle. -/
theorem a_locally_constant_material_end_label_propagates_along_each_genuine_blowdown_leaf_missing_its_spatial_cut
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {C:Set E3}(closed:IsClosed C)(orig:(0:E3)∈C)(scaled:∀ p ∈ C, ∀ t : ℝ, 0 < t → t • p ∈ C)
    {K:Set s.carrier}(ck:IsCompact K)(tag:s.carrier→ℝ)
    (constant:∀p:s.carrier,p∉K→coordinateToEuclidean (s.position p)∉C→tag=ᶠ[𝓝 p] fun _=>tag p)
    {x:E3}(xr:x∈L\S)(avoids:Disjoint (A.leaf x) C)(u:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    (∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>tag (q i)) (l:Filter ℕ) (𝓝 u))→
    ∀y∈closure (A.leaf x),∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y) ∧ Tendsto (fun i=>tag (q i)) (l:Filter ℕ) (𝓝 u):=by
  intro X
  apply vanishing_original_patch_differentials_carry_any_moving_scalar_limit_through_the_entire_leaf_closure s finer A regular hits outside xr (fun _=>tag) _ u
  intro v _ Q w hw leaf ε ep
  let y:=coordinateToEuclidean (Q.position w)
  have no:y∉C:=Set.disjoint_left.mp avoids leaf
  have nz:y≠0:=fun eq=>no (eq ▸ orig)
  let f:=(l:Filter ℕ) ×ˢ 𝓝 w
  have pc:=locally_uniform_joint_at_regular_point isOpen_ball Q.values hw (Q.analytic w hw).continuousAt
  have xc:Tendsto (fun k:ℕ × ℂ=>X k.1 (Q.parameter k.1 k.2)) f (𝓝 y):=by
    exact (coordinateToEuclidean.continuous.continuousAt.tendsto.comp pc).congr (fun k=>map_smul _ _ _)
  have escape:=joint_physical_seeds_escape_compact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) ck (shrinks.mono_left finer) nz Q.parameter xc
  have inside:∀ᶠ k:ℕ × ℂ in f,k.2∈ball (0:ℂ) (1/4096):=tendsto_snd.eventually (isOpen_ball.mem_nhds hw)
  filter_upwards [inside,escape,xc.eventually (closed.isOpen_compl.mem_nhds no)] with k dom off cut
  have away:coordinateToEuclidean (s.position (Q.parameter k.1 k.2))∉C:=fun h=>cut (scaled _ h _ (A.positive _))
  have emb:IsEmbedding (fun p:s.carrier=>a k.1 • s.position p):=
    (Homeomorph.smulOfNeZero (a k.1) (A.positive _).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have cont:ContinuousAt (Q.parameter k.1) k.2:=emb.isInducing.continuousAt_iff.mpr (Q.differentiable _ _ dom).continuousAt
  have eq:(fun z=>tag (Q.parameter k.1 z))=ᶠ[𝓝 k.2] fun _=>tag (Q.parameter k.1 k.2):=cont.tendsto.eventually (constant _ off away)
  exact ⟨eq.differentiableAt_iff.mpr (differentiableAt_const _),by rw [eq.fderiv_eq,fderiv_const_apply,norm_zero];exact ep⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_locally_constant_material_end_label_propagates_along_each_genuine_blowdown_leaf_missing_its_spatial_cut
