import TwoAxisHelicoid.PaperAtEachNonzeroSingularityOfASpecifiedUnmarkedFlatBlowdownEveryActualCompactAnnularRectangleHasAnEmbeddedOriginalSpiralWithUniformCurvatureAndNormalControlThroughItsEntireInterturnBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff
private theorem choose_slow_rectangle_count {l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){P:ℕ→ℕ→Prop}
    (window:∀j,∀ᶠ i in (l:Filter ℕ),P i j){μ:ℕ→ℝ}(pos:∀i,0≤μ i)(tiny:Tendsto μ (l:Filter ℕ) (𝓝 0)):
    ∃k:ℕ→ℕ,Tendsto k (l:Filter ℕ) atTop ∧ Tendsto (fun i=>μ i*((k i:ℝ)+1)^2) (l:Filter ℕ) (𝓝 0) ∧
      ∀ᶠ i in (l:Filter ℕ),P i (k i):=by
  classical
  let e:=fun j:ℕ=>1/((j:ℝ)+1)
  have ep(j):0<e j:=by dsimp [e];positivity
  let Q:=fun i j=>P i j ∧ μ i*((j:ℝ)+1)^2<e j
  have each(j):∀ᶠ i in (l:Filter ℕ),Q i j:=by
    have tend:Tendsto (fun i=>μ i*((j:ℝ)+1)^2) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using tiny.mul_const (((j:ℝ)+1)^2)
    exact (window j).and (tend.eventually (gt_mem_nhds (ep j)))
  let k:=fun i=>Nat.findGreatest (Q i) i
  have kinf:Tendsto k (l:Filter ℕ) atTop:=by
    refine tendsto_atTop.2 fun j=>?_
    filter_upwards [finer (eventually_ge_atTop j),each j] with i ji ok
    exact Nat.le_findGreatest ji ok
  have good:∀ᶠ i in (l:Filter ℕ),Q i (k i):=by
    filter_upwards [each 0] with i ok
    exact Nat.findGreatest_spec (Nat.zero_le i) ok
  have decay:Tendsto (fun i=>e (k i)) (l:Filter ℕ) (𝓝 0):=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp kinf
  exact ⟨k,kinf,squeeze_zero' (Eventually.of_forall fun i=>mul_nonneg (pos i) (sq_nonneg _)) (good.mono fun _ hi=>hi.2.le) decay,good.mono fun _ hi=>hi.1⟩
theorem every_nonzero_singularity_in_one_specified_unmarked_flat_blowdown_plane_has_genuine_embedded_polar_spirals_with_diverging_turn_count_and_radial_ratio_and_vanishing_relative_thickness
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n o:E3}(so:o∈S)(nz:o≠0)(flat:IsFlatBlowdownPlane A n (inner ℝ o n))
    {R:ℝ}(rp:0<R)(small:R<‖o‖){μ:ℕ→ℝ}(pos:∀i,0≤μ i)(tiny:Tendsto μ (l:Filter ℕ) (𝓝 0)):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun z:ℝ×ℝ=>o+concentrationPlaneInclusion flat.1 (z.1 • orientationRay (z.2:OrientationCircle))
    let D:=fun j:ℕ=>Icc (R/((j:ℝ)+1)) R ×ˢ Icc (0:ℝ) (j:ℝ)
    let E:=fun j:ℕ=>Icc (R/((j:ℝ)+1)) R ×ˢ Icc (0:ℝ) ((j:ℝ)-1)
    let ε:=fun j:ℕ=>1/((j:ℝ)+1)^2
    ∃k:ℕ→ℕ,Tendsto k (l:Filter ℕ) atTop ∧ Tendsto (fun i=>μ i*((k i:ℝ)+1)^2) (l:Filter ℕ) (𝓝 0) ∧
    ∀ᶠ i in (l:Filter ℕ),∃δ>0,∃G:ℝ×ℝ→s.carrier,
      let H:=fun z=>inner ℝ (Z i (G z)-o) n
      IsEmbedding (fun z:D (k i)=>G z.val) ∧
        (∀z∈D (k i), |H z| < min δ (ε (k i)) ∧ inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ Z i (G z)=Y z+H z • n) ∧
        ((∀z∈E (k i),H z<H (z.1,z.2+1)) ∨ (∀z∈E (k i),H (z.1,z.2+1)<H z)) ∧
        ∀z∈D (k i),∀p:s.carrier,dist (Z i p) (Y z)<δ →
          surfaceCurvatureScale s.position p<ε (k i)*a i ∧
          (‖N (coordinateToEuclidean (s.position p))-n‖<ε (k i) ∨ ‖N (coordinateToEuclidean (s.position p))+n‖<ε (k i)):=by
  intro Z Y D E ε
  let P:=fun (i j:ℕ)=>∃δ>0,∃G:ℝ×ℝ→s.carrier,
      let H:=fun z=>inner ℝ (Z i (G z)-o) n
      IsEmbedding (fun z:D j=>G z.val) ∧
        (∀z∈D j, |H z| < min δ (ε j) ∧ inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ Z i (G z)=Y z+H z • n) ∧
        ((∀z∈E j,H z<H (z.1,z.2+1)) ∨ (∀z∈E j,H (z.1,z.2+1)<H z)) ∧
        ∀z∈D j,∀p:s.carrier,dist (Z i p) (Y z)<δ →
          surfaceCurvatureScale s.position p<ε j*a i ∧
          (‖N (coordinateToEuclidean (s.position p))-n‖<ε j ∨ ‖N (coordinateToEuclidean (s.position p))+n‖<ε j)
  change ∃k:ℕ→ℕ,Tendsto k (l:Filter ℕ) atTop ∧ Tendsto (fun i=>μ i*((k i:ℝ)+1)^2) (l:Filter ℕ) (𝓝 0) ∧ ∀ᶠ i in (l:Filter ℕ),P i (k i)
  apply choose_slow_rectangle_count (P:=P) finer _ pos tiny
  intro j
  have jp:0<(j:ℝ)+1:=by positivity
  have lo:R/((j:ℝ)+1)≤R:=div_le_self rp.le (by linarith only [Nat.cast_nonneg (α:=ℝ) j])
  obtain ⟨δ,dp,graphs⟩:=every_nonzero_singularity_in_one_true_flat_level_supports_an_embedded_original_polar_spiral_with_small_curvature_and_nearly_polar_normals_on_its_entire_material_band s normal finer sh A blow regular hits outside so nz flat (div_pos rp jp) lo small (j:ℝ) (show 0<ε j by dsimp [ε];positivity)
  exact graphs.mono fun i gr=>⟨δ,dp,gr⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_singularity_in_one_specified_unmarked_flat_blowdown_plane_has_genuine_embedded_polar_spirals_with_diverging_turn_count_and_radial_ratio_and_vanishing_relative_thickness
