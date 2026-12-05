import TwoAxisHelicoid.PaperOnePlanarOriginalBlowdownShellCarriesEssentialProjectedMaterialCirclesWithUniformSignedNormalAndChordBounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval

/-- Along one increasing subsequence of the original scales of a planar
shell, all essential circles have the same signed limiting physical pole.
Their filled disks in the specified complex coordinate, heights, and
normal errors are each controlled by the explicit radius 1/(k+1). -/
theorem one_planar_original_blowdown_shell_has_a_single_fixed_signed_pole_and_a_sequence_of_shrinking_enclosing_material_circles
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {M:Type*}[TopologicalSpace M](j:s.carrier≃ₜM)(E:PuncturedComplexEnd M)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(un:‖n‖=1)(plane:∀x∈L,1/3<‖x‖→‖x‖<3→inner ℝ x n=0)

    : ∃m:E3,(m=n ∨ m= -n) ∧ ∃f:ℕ→ℕ,StrictMono f ∧
        Nonempty (∀k:ℕ,EnclosingProjectedMaterialCircle s j E N (a (f k)) un m (1/((k:ℝ)+1))):=by
  classical
  let e(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let Circles (k i:ℕ)(m:E3):=EnclosingProjectedMaterialCircle s j E N (a i) un m (e k)
  have poll(k:ℕ):∃ᶠ i in atTop,Nonempty (Circles k i n) ∨ Nonempty (Circles k i (-n)):=by
    have ep:0<e k:=by dsimp [e];positivity
    have row:=one_planar_original_blowdown_shell_eventually_supplies_an_enclosing_projected_circle_with_one_uniform_signed_pole s normal j E finer sh A blow reg hits outside un plane ep
    exact frequently_atTop.mpr fun b=>((eventually_ge_atTop b).filter_mono finer |>.and row).exists
  obtain ⟨f,inc,choice⟩:=extraction_forall_of_frequently poll
  have side:∃m:E3,(m=n ∨ m= -n) ∧ ∃ᶠ k in atTop,Nonempty (Circles k (f k) m):=by
    by_cases pos:∃ᶠ k in atTop,Nonempty (Circles k (f k) n)
    · exact ⟨n,Or.inl rfl,pos⟩
    · refine ⟨-n,Or.inr rfl,?_⟩
      exact ((not_frequently.mp pos).mono fun k hk=>(choice k).resolve_left hk).frequently
  obtain ⟨m,sign,freq⟩:=side
  obtain ⟨g,ginc,cap⟩:=extraction_of_frequently_atTop freq
  refine ⟨m,sign,f ∘ g,inc.comp ginc,⟨fun k=>?_⟩⟩
  let D: Circles (g k) (f (g k)) m:=(cap k).some
  have small:e (g k)≤e k:=by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add (Nat.cast_le.mpr (ginc.id_le k)) le_rfl
  exact {D with
    small:=D.small.trans (ball_subset_ball small)
    height:=fun z=>(D.height z).trans_le small
    normal:=fun z=>(D.normal z).trans_le small}
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_planar_original_blowdown_shell_has_a_single_fixed_signed_pole_and_a_sequence_of_shrinking_enclosing_material_circles
