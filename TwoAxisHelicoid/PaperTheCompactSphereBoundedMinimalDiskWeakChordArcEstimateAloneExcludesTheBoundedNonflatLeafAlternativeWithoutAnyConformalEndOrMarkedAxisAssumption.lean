import TwoAxisHelicoid.PaperACompactEmbeddedMinimalDiskCenteredAtAnActualOriginalHighCurvaturePointWouldViolateEveryWeakChordArcConstantIfAnyUnmarkedLeafWereBoundedAndNonflat
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- Weak chord-arc on those compact embedded minimal disks cut from an original surface by spheres centered at a material point. Each component of a transverse cut has disk closure and its boundary lies on the given sphere. -/
def WeakChordArcOnCenteredCompactOriginalDisks (s:PaperSurface):Prop:=
  ∃δ:ℝ,0<δ ∧ ∀a:ℝ,0<a → ∀p:s.carrier,∀r>0,
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    TransverseDiskCutAt (fun w=>a • s.position w) (X p) r →
    ∀q∈connectedComponentIn (X ⁻¹' ball (X p) (δ*r)) p,HasShortPhysicalPath X p q (r/2)

/-- The disk estimate in the exact centered-sphere geometry is the only additional hypothesis in this implication. The cutoff may be restricted to sufficiently small relative radii in the proof. -/
theorem the_sphere_bounded_compact_embedded_minimal_disk_weak_chord_arc_estimate_alone_rules_out_the_bounded_nonflat_leaf_alternative_for_an_unmarked_original_blowdown
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (ca:WeakChordArcOnCenteredCompactOriginalDisks s):¬∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H:=by
  intro bound
  obtain ⟨x,_,_,nz,_,failWindow⟩:=a_bounded_nonflat_unmarked_blowdown_leaf_would_violate_every_weak_chord_arc_constant_on_genuine_sphere_bounded_minimal_disks_centered_at_actual_high_curvature_points s finer sh A blow regular hits outside central yr gap bound
  obtain ⟨δ,dp,good⟩:=ca
  have xp:=norm_pos_iff.mpr nz
  let ρ:=‖x‖/256
  have rp:0<ρ:=div_pos xp (by norm_num)
  have room:128*ρ≤‖x‖:=by dsimp [ρ];linarith only [xp]
  obtain ⟨i,p,q,r,rr,cut,_,_,_,_,near,long⟩:=(failWindow ρ rp room δ dp 1 zero_lt_one 0).exists
  exact long (good (a i) (A.positive i) p r (by linarith only [rr.1,rp]) cut q near)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_sphere_bounded_compact_embedded_minimal_disk_weak_chord_arc_estimate_alone_rules_out_the_bounded_nonflat_leaf_alternative_for_an_unmarked_original_blowdown
