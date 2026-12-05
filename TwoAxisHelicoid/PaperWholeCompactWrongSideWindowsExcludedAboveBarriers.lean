import TwoAxisHelicoid.PaperSignedMaterialWindowsBeyondEveryFlatBarrier
import TwoAxisHelicoid.PaperDisjointCompactPositionAndIdealLabelSetsSeparate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- Uniform exclusion of the wrong open material windows above every genuine
positive offset plane or below every negative one, on all compact sets. -/
theorem no_fill_opposite_signed_compact_material_windows_are_excluded_beyond_true_planes
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
      ∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0 ∧ (∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m)) ∧
      ∀(b:ℝ),IsFlatBlowdownPlane A m b → ∀(K:Set E3)(U:Set (RoundEndIdealCircle r)),IsCompact K → IsCompact U →
        ((0<b ∧ (∀x∈K,b≤ inner ℝ x m) ∧ ∀w∈U,g w<0) ∨ (b<0 ∧ (∀x∈K,inner ℝ x m≤b) ∧ ∀w∈U,0<g w)) →
        ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀x∈K,∀w∈U,∀q:s.carrier,
          dist (a i • coordinateToEuclidean (s.position q)) x<δ → δ≤dist (d (j q)) (w:ℂ):=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,all⟩:=no_fill_all_material_labels_beyond_a_true_plane_have_the_correct_sign
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  obtain ⟨q₀,_⟩:=horizontal 0
  let _:Nonempty s.carrier:=⟨q₀⟩
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro a sh l finer P L A origin blow reg hits outside
  obtain ⟨flat,conf,sign⟩:=all a sh finer A origin blow reg hits outside
  refine ⟨flat,conf,?_⟩
  intro b plane K U ck cu signs
  have cc:IsCompact ((fun w:RoundEndIdealCircle r=>(w:ℂ)) '' U):=cu.image continuous_subtype_val
  obtain ⟨δ,dp,ev⟩:=compact_spatial_and_material_sets_without_a_joint_limit_are_uniformly_separated l finer
    (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) ck cc (by
      rintro x hx _ ⟨w,uw,rfl⟩ hw
      obtain ⟨pos,neg⟩:=sign b plane x w hw
      rcases signs with ⟨bp,hi,lo⟩|⟨bn,lo,hi⟩
      · exact (lo w uw).not_ge (pos bp (hi x hx))
      · exact (hi w uw).not_ge (neg bn (lo x hx)))
  refine ⟨δ,dp,?_⟩
  filter_upwards [ev] with i good
  exact fun x hx w uw q near=>good x hx _ ⟨w,uw,rfl⟩ q near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_opposite_signed_compact_material_windows_are_excluded_beyond_true_planes
