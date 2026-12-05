import TwoAxisHelicoid.PaperAllFurtherRawBlowdownsOfTheOriginalAxialDiagonalContainTheEntireSingularLine
import TwoAxisHelicoid.PaperAllTrueTwoAxisBlowdownSingularSetsAreConnectedAxialIntervals
import TwoAxisHelicoid.PaperAllNonaxialIdealLabelsOffTheEquatorOccurAtTrueSingularAxisPoints
import TwoAxisHelicoid.PaperTwoTrueTransverseEndsInBothSingularPoleFibersOfOneOriginalBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- For a nonfillable original two-axis surface, one and the same
sequence of true dilations exhibits curvature concentration at *every*
point of a complete physical axis. The same axis confines the singular
set and determines the singular planes for every other honest blowdown. -/
theorem every_nonfillable_original_two_axis_surface_has_a_complete_line_of_true_curvature_on_one_scale
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    ∃m:E3,(m=e1 ∨ m=e3) ∧
      (∀(a:ℕ→ℝ),Tendsto a atTop (𝓝 0)→∀{l:Ultrafilter ℕ},(l:Filter ℕ)≤atTop→∀{S L:Set E3},
        ∀A:BlowdownRegularAtlas s a l S L,(0:E3)∈S→
        (∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)→
        (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)→
        (∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)→
        (∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
          IsFlatBlowdownPlane A m 0 ∧ ∀x∈S,x=inner ℝ x m • m ∧ IsFlatBlowdownPlane A m (inner ℝ x m)) ∧
      ∃b:ℕ→ℝ,(∀i,0<b i) ∧ Tendsto b atTop (𝓝 0) ∧ ∀t:ℝ,∀V∈𝓝 (t • m),∀B:ℝ,∀ᶠ i in atTop,
        ∃p:s.carrier,b i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>b i • s.position q) p:=by
  let _:=CS
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rr,atlas,core,target,rad,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨m,_,_,_,axis,_,_,_,all⟩:=no_fill_every_non_ray_ideal_label_off_equator_occurs_at_a_true_signed_axis_singularity
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  refine ⟨m,axis,?_,?_⟩
  · intro a sh l fin S L A org sing reg hits outside
    have parts:=all a sh fin A org sing reg hits outside
    exact ⟨parts.1,parts.2.1⟩
  obtain ⟨w,_,_,_,_,axes,_,_,_,_,a,P,L,l,A,sh,finer,org,bl,reg,hits,outside,_,plus,minus,_⟩:=
    no_fill_yields_one_raw_blowdown_sharing_both_true_transverse_marks_at_its_two_singular_poles
      s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  have frame:=all a sh finer A org bl reg hits outside
  have wa:w=e1 ∨ w=e3:=axes.imp And.left And.left
  have same:w=m:=aligned_positive_original_coordinate_axes_are_equal wa axis (frame.2.1 w plus).1
  rw [same] at plus minus
  have connected:=(the_true_singular_heights_of_a_nonfillable_two_axis_blowdown_form_one_connected_interval s horizontal vertical finer sh A
    bl reg hits outside hs normal hS no axis frame.1 frame.2.1).1
  have seg: Icc (-1:ℝ) 1⊆{t:ℝ|t • m∈P}:=connected.out (by change (-1:ℝ) • m∈P;simpa only [neg_one_smul] using minus)
    (by change (1:ℝ) • m∈P;simpa only [one_smul] using plus)
  obtain ⟨j0,_,_,bp,bs,dense⟩:=true_original_axial_singular_interval_gives_a_whole_line_of_curvature_on_a_strict_diagonal s m A.positive sh
    finer zero_lt_one (fun t ht V nv B=>finer (bl _ (seg ht) V nv B)) (fun _ _=>True) (fun _=>.of_forall fun _=>trivial)
  exact ⟨_,bp,bs,every_true_axial_height_has_diverging_curvature_on_the_growing_original_windows s m zero_lt_one dense⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonfillable_original_two_axis_surface_has_a_complete_line_of_true_curvature_on_one_scale

