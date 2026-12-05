import TwoAxisHelicoid.PaperOriginalSignedOpenArcsControlActualPositiveHeight
import TwoAxisHelicoid.PaperSameFilterMaterialNormalLimitOnFlatLevel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

/-- Extract an actual raw blowdown along given marked escaping samples. It
preserves position, ideal and Gauss limits on the same ultrafilter. A
nonpolar normal at a regular marked point excludes a flat level there. -/
theorem actual_marked_escaping_sequence_gives_raw_atlas_with_all_three_limits
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (D:s.carrier→ℂ){w:ℂ}{y b m:E3}(p:ℕ→s.carrier)
    (ang:Tendsto (D ∘ p) atTop (𝓝 w))
    (far:Tendsto (fun i=>‖coordinateToEuclidean (s.position (p i))‖) atTop atTop)
    (dir:Tendsto (fun i=>‖coordinateToEuclidean (s.position (p i))‖⁻¹ • coordinateToEuclidean (s.position (p i))) atTop (𝓝 y))
    (nb:Tendsto (fun i=>N (coordinateToEuclidean (s.position (p i)))) atTop (𝓝 b))
    (tilt:b≠m)(tilt':b≠ -m) :
    ∃(k:ℕ→ℕ)(a:ℕ→ℝ)(S L:Set E3)(l:Ultrafilter ℕ)(A:BlowdownRegularAtlas s a l S L),
      StrictMono k ∧ Tendsto a atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (0:E3)∈S ∧
    (∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p) ∧
    (∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B) ∧
    (∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V) ∧
    (∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) ∧ y∈L ∧
      w∈materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) D y ∧
      Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p (k i)))) (l:Filter ℕ) (𝓝 y) ∧
      Tendsto (fun i=>N (coordinateToEuclidean (s.position (p (k i))))) (l:Filter ℕ) (𝓝 b) ∧
      (y∉S → ¬IsFlatBlowdownPlane A m (inner ℝ y m)) := by
  let X:=coordinateToEuclidean ∘ s.position
  let c:ℕ→ℝ:=fun i=>(max 1 ‖X (p i)‖)⁻¹
  have cp(i:ℕ):0<c i:=inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  have sh:Tendsto c atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun i=>le_max_right 1 ‖X (p i)‖) far)
  have scaled:Tendsto (fun i=>c i • X (p i)) atTop (𝓝 y):=by
    apply dir.congr'
    filter_upwards [far.eventually_ge_atTop 1] with i hi
    change 1 ≤ ‖X (p i)‖ at hi
    change ‖X (p i)‖⁻¹ • X (p i)=(max 1 ‖X (p i)‖)⁻¹ • X (p i)
    rw [max_eq_right hi]
  obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s c cp sh
  have pull: Tendsto k (l:Filter ℕ) atTop:=inc.tendsto_atTop.mono_left finer
  have lim:=scaled.comp pull
  have normlim:=nb.comp pull
  have yl:y∈L:=by
    by_contra miss
    obtain ⟨V,mem,away⟩:=outside _ miss
    obtain ⟨i,inside,absent⟩:=((lim.eventually mem).and (finer away)).exists
    exact absent (p (k i)) inside
  refine ⟨k,c ∘ k,P,L,l,A,inc,sh.comp inc.tendsto_atTop,finer,org,blow,reg,hits,outside,yl,⟨p ∘ k,lim,ang.comp pull⟩,lim,normlim,?_⟩
  intro regular flat
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  rcases same_filter_material_normal_limit_on_flat_level unit orth A finer reg hits outside ⟨yl,regular⟩ flat rfl (p:=p ∘ k) lim normlim with h|h
  · exact tilt h
  · exact tilt' h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_marked_escaping_sequence_gives_raw_atlas_with_all_three_limits
