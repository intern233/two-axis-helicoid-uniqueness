import TwoAxisHelicoid.PaperEveryOriginalMaterialSequenceAtANonzeroGenuineSingularityProducesAProperlyEmbeddedNonflatWholePointedMinimalPlane
import TwoAxisHelicoid.PaperEveryAffineHeightWindowOfEveryPointedNonflatMinimalPlaneContainsOriginalCurvatureCoresInAllDirectionsAtUniformlyComparableScales
import TwoAxisHelicoid.PaperUniformDirectionalExcursionsOfPointedMinimalLimitsTransferToTheEntireOriginalSequenceInsideOneBoundedGeodesicParameterDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- One original curvature sequence has comparable high-curvature material points in every prescribed physical height interval, simultaneously in all spatial directions on every sufficiently late index. -/
theorem every_nonzero_singularity_has_a_pointed_sequence_on_which_actual_original_curvature_cores_of_comparable_scale_visit_every_prescribed_height_window_simultaneously_in_all_directions
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃w:s.carrier,a i • coordinateToEuclidean (s.position w)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) w)
    (p:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(ι:ℕ→ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ),Tendsto ι atTop atTop ∧
      Tendsto (fun j=>a (ι j) • X (q j)) atTop (𝓝 z) ∧
      (∀j,HasShortPhysicalPath (fun v=>a (ι j) • X v) (p (ι j)) (q j) (1/((j:ℝ)+1))) ∧
      Tendsto (fun j=>b j/a (ι j)) atTop atTop ∧
      let Y:=fun j (v:s.carrier)=>b j • (s.position v-s.position (q j))
      let Z:=fun j (v:s.carrier)=>b j • (X v-X (q j))
      (∀j,0<b j ∧ surfaceCurvatureScale (Y j) (q j)=1) ∧
      (∀R>0,∀ᶠ j in atTop,∀v:s.carrier,‖Z j v‖<R → surfaceCurvatureScale (Y j) v≤2) ∧
      ∀H:ℝ,∀ε>0,∃K:ℕ,∀ᶠ j in atTop,∀n:E3,‖n‖=1→∃w:s.carrier,‖Z j w‖<(K:ℝ) ∧
        1<((K:ℝ)+1)*surfaceCurvatureScale (fun t=>b j • s.position t) w ∧ |inner ℝ (Z j w) n-H|<ε:=by
  intro X
  obtain ⟨ι,q,b,it,qz,path,grow,unit,cur,all⟩:=every_original_material_sequence_at_a_nonzero_genuine_singularity_produces_a_properly_embedded_entire_nonflat_pointed_minimal_plane s ap shr z nz sing p hit
  refine ⟨ι,q,b,it,qz,path,grow,?_⟩
  intro Y Z
  refine ⟨unit,cur,?_⟩
  intro H ε ep
  apply an_increasing_family_of_windows_eventually_sufficient_at_each_free_ultrafilter_is_sufficient_on_the_whole_sequence
  · intro j k K sub h n un
    obtain ⟨w,bounded,cur,height⟩:=h n un
    have kk:(k:ℝ)≤(K:ℝ):=by exact_mod_cast sub
    refine ⟨w,bounded.trans_le kk,cur.trans_le ?_,height⟩
    exact mul_le_mul_of_nonneg_right (add_le_add_left kk 1) (surfaceCurvatureScale_nonnegative _ _)
  · intro l finer
    obtain ⟨F,⟨A⟩,proper,_,_,zero,lim,_,_,side⟩:=all l finer
    obtain ⟨K,allK⟩:=A.comparable_original_curvature_points_in_every_oriented_slab (fun i=>(unit i).1) proper zero side H ep
    refine ⟨K,?_⟩
    simpa only [Z,X,centeredCurvatureDilation,comp_apply,map_smul,map_sub] using allK
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_singularity_has_a_pointed_sequence_on_which_actual_original_curvature_cores_of_comparable_scale_visit_every_prescribed_height_window_simultaneously_in_all_directions
