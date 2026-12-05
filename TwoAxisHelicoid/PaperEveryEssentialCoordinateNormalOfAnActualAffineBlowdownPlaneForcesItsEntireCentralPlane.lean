import TwoAxisHelicoid.PaperAnEssentialCartesianHeightCreatesEquatorialConcentrationOfEntirePhysicalSectionsInItsOwnDirection
import TwoAxisHelicoid.PaperActualWholeCoordinateSectionConcentrationForcesASingularOrDoubleOrEntireAffineLeafContact
import TwoAxisHelicoid.PaperSingularDoubleOrHorizontalSingleContactsOnTheAxialEquatorForceTheWholeCentralPlane
import TwoAxisHelicoid.PaperPlanarLeafTangent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Essentiality of the original height differential orthogonal to any
actual affine coordinate plane of a blowdown forces that same blowdown
to contain the whole central plane with its true flat tangent leaves. -/
theorem an_essential_directional_differential_normal_to_a_genuine_affine_level_forces_the_whole_central_level
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)(k:Fin 3)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {d:ℝ}(seed:IsFlatBlowdownPlane A (EuclideanSpace.single k 1) d):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0)→
    IsFlatBlowdownPlane A (EuclideanSpace.single k 1) 0:=by
  let _:=T
  intro E he Y essential
  obtain ⟨B,bc,b,g⟩:=an_essential_actual_cartesian_height_forces_unbounded_component_multiplicity_on_its_own_equator_at_all_scales ⟨s,hs⟩ normal hT k E he essential
  obtain ⟨d',high⟩:=high_whole_cartesian_component_concentration_is_singular_or_double_or_on_an_entire_constant_height_leaf s hs normal k
  obtain ⟨c,out,large⟩:=(bc.dense_compl ℝ).exists_mem_open (isOpen_Ioi (a:=max b d')) nonempty_Ioi
  have cb:b < |c|:=lt_of_lt_of_le ((le_max_left b d').trans_lt large) (le_abs_self _)
  have cd:d' < |c|:=lt_of_lt_of_le ((le_max_right b d').trans_lt large) (le_abs_self _)
  obtain ⟨x,len,zero,many⟩:=g c cb out a A.positive shrinks l finer
  obtain ⟨support,contact⟩:=high c cd A finer regular hits outside x many
  let m:E3:=EuclideanSpace.single k 1
  have value(y:E3):inner ℝ y m=y k:=by rw [real_inner_comm,show m=EuclideanSpace.single k 1 from rfl,EuclideanSpace.inner_single_left,map_one,one_mul]
  have nz:x≠0:=by rintro rfl;simp at len
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  suffices IsFlatBlowdownPlane A m (inner ℝ x m) by simpa only [value,zero] using this
  apply a_nonzero_singular_double_or_flat_regular_contact_at_a_parallel_height_forces_that_entire_flat_level s finer shrinks A blowup regular hits outside nc un orth seed nz
  rcases contact with sing|dbl|flat
  · exact Or.inl sing
  · exact Or.inr (Or.inl dbl)
  by_cases sx:x∈S
  · exact Or.inl sx
  have reg:x∈L \ S:=⟨support,sx⟩
  let P:E3→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin 3=>ℝ) k
  have ti:=A.leaf_tangent_of_constant_height reg P (d:=x k) flat
  exact Or.inr (Or.inr ⟨reg,fun y hy v hv=>(value _).trans (ti y hy v hv)⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_directional_differential_normal_to_a_genuine_affine_level_forces_the_whole_central_level
