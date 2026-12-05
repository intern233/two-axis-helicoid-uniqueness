import TwoAxisHelicoid.PaperEveryNontrivialOrderedFrameVerticalChordInsideAnAlignedTransversePhysicalBufferTransportsItsEntireTrueNormalRankIntoItsInteriorMaterialFiber
import TwoAxisHelicoid.PaperAllOriginalMaterialHitsOnThePhysicalOpenChordBetweenTwoReturnsOfAnOrderedGraphFiberInjectIntoItsActualOpenHeightFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem the_actual_chord_between_any_two_distinct_ordered_heights_of_an_aligned_material_frame_gives_a_nonzero_true_normal_return_whose_whole_rank_is_bounded_by_its_original_fiber
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v){m:E3}(unit:‖m‖=1)
    (aligned:‖graphFrameHorizontal T m‖≤1/32)(o:E3)(p₀ p₁:s.carrier){ρ φ lo hi r:ℝ}(rp:0<r)(lt:lo<hi)(fit:hi-lo≤r):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let B:=T.toLinearMap.comp surfaceCartesianEquiv.toLinearMap
    let π:=fun z:E3=>z-inner ℝ z m • m
    B (X p₀-o)=otherHalfBandMap (ρ,φ,lo) → B (X p₁-o)=otherHalfBandMap (ρ,φ,hi) →
    (∀p∈({p₀,p₁}:Set s.carrier),∀v:s.carrier,dist (X v) (X p)≤8*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    ∃p q:s.carrier,((p=p₀ ∧ q=p₁) ∨ (p=p₁ ∧ q=p₀)) ∧ inner ℝ (X p) m < inner ℝ (X q) m ∧
      ∃g:C(unitInterval,ℝ),g 1=inner ℝ (X q) m ∧ inner ℝ (X p) m<g 0 ∧
        (∀t,π (X p)+t.val • (π (X q)-π (X p))+g t • m∈ball (X p) (8*r)∩range X) ∧
        Nonempty ({h:ℝ|inner ℝ (X p) m<h ∧ h<g 0 ∧ π (X p)+h • m∈range X} ↪
          {h:ℝ|lo<h ∧ h<hi ∧ ∃v:s.carrier,B (X v-o)=otherHalfBandMap (ρ,φ,h)}):=by
  intro X B π left right trans
  let d:=X p₁-X p₀
  have coord:B d=otherHalfBandMap (ρ,φ,hi)-otherHalfBandMap (ρ,φ,lo):=by
    rw [show d=(X p₁-o)-(X p₀-o) by dsimp [d];abel,B.map_sub,right,left]
  have vert:graphFrameHorizontal T d=0:=by
    apply Complex.ext
    · have c:B d 0=ρ*Real.cos φ-ρ*Real.cos φ:=congrFun coord 0
      change B d 0=0
      exact c.trans (sub_self _)
    · have c:B d 1=ρ*Real.sin φ-ρ*Real.sin φ:=congrFun coord 1
      change B d 1=0
      exact c.trans (sub_self _)
  have height:T (surfaceCartesianEquiv d) 2=hi-lo:=congrFun coord 2
  have len:‖d‖=hi-lo:=by
    have sq:=graphFrameHorizontal_norm_identity T orth d
    rw [vert,norm_zero,height] at sq
    have eq:‖d‖^2=(hi-lo)^2:=by linarith only [sq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans ((congrArg Real.sqrt eq).trans (Real.sqrt_sq (sub_nonneg.mpr lt.le)))
  have comp:0 < |T (surfaceCartesianEquiv m) 2|:=by
    by_contra! false
    have id:=graphFrameHorizontal_norm_identity T orth m
    rw [unit,one_pow] at id
    nlinarith only [id,mul_self_le_mul_self (norm_nonneg _) aligned,abs_eq_zero.mp (le_antisymm false (abs_nonneg _))]
  have neq:inner ℝ (X p₁) m≠inner ℝ (X p₀) m:=by
    have positive:0 < |inner ℝ d m|:=by rw [((the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame T orth unit d).2 vert).2,len];exact mul_pos comp (sub_pos.mpr lt)
    change 0 < |inner ℝ (X p₁-X p₀) m| at positive
    rw [inner_sub_left] at positive
    exact sub_ne_zero.mp (abs_pos.mp positive)
  have both(p q:s.carrier)(pair:(p=p₀ ∧ q=p₁) ∨ (p=p₁ ∧ q=p₀))(ord:inner ℝ (X p) m < inner ℝ (X q) m):
      ∃g:C(unitInterval,ℝ),g 1=inner ℝ (X q) m ∧ inner ℝ (X p) m<g 0 ∧
        (∀t,π (X p)+t.val • (π (X q)-π (X p))+g t • m∈ball (X p) (8*r)∩range X) ∧
        Nonempty ({h:ℝ|inner ℝ (X p) m<h ∧ h<g 0 ∧ π (X p)+h • m∈range X} ↪
          {h:ℝ|lo<h ∧ h<hi ∧ ∃v:s.carrier,B (X v-o)=otherHalfBandMap (ρ,φ,h)}):=by
    have hv:graphFrameHorizontal T (X q-X p)=0:=by
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact vert
      · have h:graphFrameHorizontal T (-d)= -graphFrameHorizontal T d:=by apply Complex.ext <;> simp [graphFrameHorizontal]
        simpa only [d,neg_sub,vert,neg_zero] using h
    have close:dist (X q) (X p)≤r:=by
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [dist_eq_norm];exact len.le.trans fit
      · rw [dist_comm,dist_eq_norm];exact len.le.trans fit
    have mem:p∈({p₀,p₁}:Set s.carrier):=by rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    obtain ⟨g,endPt,jump,material,⟨into⟩⟩:=an_actual_chord_vertical_in_an_aligned_ordered_frame_with_increasing_true_height_has_a_genuine_return_in_the_true_normal_fiber_with_full_rank_control s normal ap T orth unit aligned rp hv ord close (trans p mem)
    obtain ⟨out⟩:=the_interior_original_material_hits_on_the_spatial_chord_between_two_ordered_framed_heights_inject_into_the_complete_original_height_fiber_in_either_direction X B o (X p) (X q) lt (by
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨left,right⟩
      · exact Or.inr ⟨right,left⟩)
    exact ⟨g,endPt,jump,material,⟨into.trans out⟩⟩
  rcases lt_or_gt_of_ne neq with down|up
  · exact ⟨p₁,p₀,Or.inr ⟨rfl,rfl⟩,down,both _ _ (Or.inr ⟨rfl,rfl⟩) down⟩
  · exact ⟨p₀,p₁,Or.inl ⟨rfl,rfl⟩,up,both _ _ (Or.inl ⟨rfl,rfl⟩) up⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_chord_between_any_two_distinct_ordered_heights_of_an_aligned_material_frame_gives_a_nonzero_true_normal_return_whose_whole_rank_is_bounded_by_its_original_fiber
