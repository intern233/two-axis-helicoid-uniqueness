import TwoAxisHelicoid.PaperPositiveRadialArcsAboveRegularPuncturedPlane
import TwoAxisHelicoid.PaperRawPositiveRadialArcLimits
import TwoAxisHelicoid.PaperRadialDistancePhysicalPaths
import TwoAxisHelicoid.PaperUniformHalfspaceCompactSelection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval NNReal

/-- Every fixed radial intrinsic ball in anchored avoiding immersions is
eventually contained in one compact subset of the positive halfspace.
This includes centers and near-minimizing paths varying with the index. -/
theorem BlowdownRegularAtlas.radial_balls_of_avoiding_immersions_trapped_over_regular_punctured_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (un:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (P:E3→L[ℝ]ℂ) (split:∀ v:E3,‖v‖≤‖P v‖+|(innerSL ℝ m) v|)
    (central:∀y∈S,(innerSL ℝ m) y=0→y=0)
    (side:∀ y∈A.leaf x,0<(innerSL ℝ m) y ∧ ¬HasDoubleNormalSheets s N a l S L y)
    (full:∀ y,(innerSL ℝ m) y=0 → y≠0 → y∈closure (A.leaf x))
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (X:ℕ→M→E3) (g:ℕ→SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p:ℕ→M)
    (sm:∀ j,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 (X j))
    (speed:∀ (j:ℕ) (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),Real.sqrt ((g j).inner q v v)=
      ‖mvfderiv 𝓘(ℝ,ℂ) (X j) q v‖/‖X j q‖)
    {C:Set E3} (cc:IsCompact C) (inside:C⊆{y|0<(innerSL ℝ m) y}) (start:∀ j,X j (p j)∈C)
    (pos:∀ j q,0<(innerSL ℝ m) (X j q)) (avoid:∀ᶠ j in (l:Filter ℕ),∀ q,X j q∉range (fun w:s.carrier=>a j • coordinateToEuclidean (s.position w)))
    (R:ℝ≥0) :
    ∃ n:ℕ,∀ᶠ j in (l:Filter ℕ),∀ q:M,riemannianEDistOf (g j) (p j) q≤R →X j q∈positiveHalfspaceCore m n := by
  classical
  let E:=fun j=>X j '' {q | riemannianEDistOf (g j) (p j) q≤R}
  obtain ⟨n,large⟩:=eventual_uniform_halfspace_compact_of_selected_limits finer m E (by
    intro u chosen
    let q(j:ℕ):M:=if h:u j∈E j then h.choose else p j
    have near(j:ℕ):riemannianEDistOf (g j) (p j) (q j)≤R:=by
      dsimp only [q]
      split
      · exact (‹u j∈E j›).choose_spec.1
      · simp [riemannianEDistOf,Manifold.riemannianEDist_self]
    have end_eq:∀ᶠ j in (l:Filter ℕ),X j (q j)=u j:=chosen.mono (fun j hj=>by
      simpa only [q,dite_eq_left hj] using hj.choose_spec.2)
    have paths(j:ℕ):=radial_distance_supplies_uniform_physical_path (g j) (sm j)
      (fun z eq=>by have positive:=pos j z;rw [eq,map_zero] at positive;exact (lt_irrefl _ positive))
      (speed j) (p j) (q j) R (near j)
    choose γ src dst sub lr ld using paths
    have pass:∀ᶠ j in (l:Filter ℕ),∀ t,γ j t∉range (fun w:s.carrier=>a j • coordinateToEuclidean (s.position w)):=by
      filter_upwards [avoid] with j free t
      obtain ⟨w,eq⟩:=sub j (mem_range_self t)
      rw [←eq]
      exact free w
    obtain ⟨f,conv,hpos⟩:=A.positive_radial_arcs_stay_above_a_regular_punctured_plane finer reg regular hits outside N nc un orth
      P (innerSL ℝ m) split central side full γ cc inside (fun j=>by rw [src];exact start j)
      (fun j t=>by obtain ⟨w,eq⟩:=sub j (mem_range_self t);rw [←eq];exact pos j w) pass lr ld
    refine ⟨_,?_,(conv.tendsto_at 1).congr' ?_⟩
    · rw [real_inner_comm]
      exact hpos 1
    · exact end_eq.mono (fun j hj=>(dst j).trans hj))
  refine ⟨n,large.mono (fun j clip q hq=>clip ⟨q,hq,rfl⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.radial_balls_of_avoiding_immersions_trapped_over_regular_punctured_plane

