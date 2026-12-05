import TwoAxisHelicoid.PaperEveryMovingMaterialCenterAtANonzeroBlowdownSingularityHasFullAnnularEquatorialConesOfUniformOriginalNormalTiltAndCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem an_eventual_bound_on_each_fixed_annulus_extends_to_an_inner_radius_vanishing_more_slowly_than_any_prescribed_microscale
    {l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){Q:ℕ→ℝ→Prop}
    (bounds:∀r>0,∀ᶠ i in (l:Filter ℕ),Q i r){μ:ℕ→ℝ}(pos:∀i,0≤μ i)
    (tiny:Tendsto μ (l:Filter ℕ) (𝓝 0)):
    ∃ρ:ℕ→ℝ,(∀i,0<ρ i) ∧ Tendsto ρ (l:Filter ℕ) (𝓝 0) ∧
      Tendsto (fun i=>μ i / ρ i) (l:Filter ℕ) (𝓝 0) ∧ ∀ᶠ i in (l:Filter ℕ),Q i (ρ i):=by
  classical
  let e:=fun j:ℕ => 1/((j:ℝ)+1)
  have ep(j):0<e j:=by dsimp [e];positivity
  let P:=fun i j=>Q i (e j) ∧ μ i<(e j)^2
  have each(j):∀ᶠ i in (l:Filter ℕ),P i j:=by
    exact (bounds _ (ep j)).and (tiny.eventually (gt_mem_nhds (sq_pos_of_pos (ep j))))
  let k:=fun i=>Nat.findGreatest (P i) i
  have kinf:Tendsto k (l:Filter ℕ) atTop:=by
    refine tendsto_atTop.2 fun j=>?_
    filter_upwards [finer (eventually_ge_atTop j),each j] with i ji ok
    exact Nat.le_findGreatest ji ok
  have prop:∀ᶠ i in (l:Filter ℕ),P i (k i):=by
    filter_upwards [each 0] with i ok
    exact Nat.findGreatest_spec (Nat.zero_le i) ok
  have decay:Tendsto (fun i=>e (k i)) (l:Filter ℕ) (𝓝 0):=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp kinf
  refine ⟨fun i=>e (k i),fun i=>ep _,decay,?_,prop.mono fun _ hi=>hi.1⟩
  refine squeeze_zero' (Eventually.of_forall fun i=>div_nonneg (pos i) (ep _).le) ?_ decay
  filter_upwards [prop] with i ok
  exact (div_le_iff₀ (ep _)).2 (by simpa [pow_two] using ok.2.le)

theorem every_actual_equatorial_wedge_about_a_chosen_material_core_of_one_blowdown_extends_to_a_vanishing_inner_radius_dominating_every_prescribed_microscale
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∀ε>0,∃η>0,∀{n o:E3},o∈S → o≠0 → IsFlatBlowdownPlane A n (inner ℝ o n) →
      ∀b:ℕ→s.carrier,Tendsto (fun i=>X i (b i)) (l:Filter ℕ) (𝓝 o) →
      ∀R:ℝ,R<‖o‖/4 → ∀μ:ℕ→ℝ,(∀i,0≤μ i) → Tendsto μ (l:Filter ℕ) (𝓝 0) →
      ∃ρ:ℕ→ℝ,(∀i,0<ρ i) ∧ Tendsto ρ (l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>μ i/ρ i) (l:Filter ℕ) (𝓝 0) ∧
      ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
        ρ i≤dist (X i p) (X i (b i)) → dist (X i p) (X i (b i))≤R →
        |inner ℝ (X i p-X i (b i)) n|≤η*dist (X i p) (X i (b i)) →
        ‖n-unorientedNormalProj (N (coordinateToEuclidean (s.position p))) n‖<ε ∧
        dist (X i p) (X i (b i))*surfaceCurvatureScale (fun q=>a i • s.position q) p≤192:=by
  intro X ε ep
  obtain ⟨η,hp,all⟩:=the_actual_annular_equatorial_cones_based_at_any_chosen_material_sequence_approaching_a_nonzero_singularity_have_uniform_original_normal_tilt_and_curvature s normal finer sh A blow regular hits outside ε ep
  refine ⟨η,hp,?_⟩
  intro n o so onz flat b cv R low μ pos tiny
  exact an_eventual_bound_on_each_fixed_annulus_extends_to_an_inner_radius_vanishing_more_slowly_than_any_prescribed_microscale finer (all so onz flat b cv R low) pos tiny
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_equatorial_wedge_about_a_chosen_material_core_of_one_blowdown_extends_to_a_vanishing_inner_radius_dominating_every_prescribed_microscale
