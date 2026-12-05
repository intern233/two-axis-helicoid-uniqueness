import TwoAxisHelicoid.PaperCompactMaterialNodalPiecesPreserveEveryInteriorPointOfTheirPositiveComponent
import TwoAxisHelicoid.PaperTruncatedPolarHalfPlaneParameterRectanglesAreCompactAndOmitLargerRadii
import TwoAxisHelicoid.PaperAComponentMissingBothAngularEdgesHasAnArbitrarilySharpOuterHalfPlaneBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology unitInterval RealInnerProductSpace

/-- Maximum principle on actual compact material pieces clipped to one
nodal component. The two angular edges and the compact inner arc together
meet every positive nodal domain of the exterior sheet. -/
theorem every_positive_nodal_component_on_a_true_exterior_half_plane_meets_its_material_boundary
    (s:PaperSurface)(h y:E3→L[ℝ]ℝ){B:ℝ}(bp:0<B)(G:C(unitInterval×Ici B,s.carrier))(inj:Injective G):
    let X:=coordinateToEuclidean ∘ s.position
    let H:=fun z=>h (X (G z))
    (∀T,∀z:unitInterval×Ici B,B<(z.2:ℝ)→(z.2:ℝ)<T→0<(z.1:ℝ)→(z.1:ℝ)<1→
      G z∈interior (G '' materialPolarRectangle B T)) →
    (∀z:unitInterval×Ici B,y (X (G z))=(z.2:ℝ)*Real.sin (Real.pi*(z.1:ℝ))) →
    (∀k>0,∃Q:ℝ,∀r:Ici B,Q≤(r:ℝ) → ∀a b:unitInterval,|H (a,r)-H (b,r)|≤(k*(r:ℝ))*dist a b) →
    ∀p:unitInterval×Ici B,0<H p → ∃z∈connectedComponentIn {x|0<H x} p,(z.2:ℝ)=B ∨ z.1=0 ∨ z.1=1:=by
  intro X H inside linear speed p positive
  classical
  let U:Set (unitInterval×Ici B):={x|0<H x}
  let C:=connectedComponentIn U p
  have ch:Continuous H:=h.continuous.comp ((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).comp G.continuous)
  let _ : LocallyConnectedSpace unitInterval:=(isQuotientMap_projIcc (a:=(0:ℝ)) (b:=1) (h:=zero_le_one)).isCoinducing.locallyConnectedSpace
  let project:=fun r:ℝ=>(⟨max B r,le_max_left B r⟩:Ici B)
  have pr:Continuous project:=(continuous_const.max continuous_id).subtype_mk _
  have pid:project ∘ (Subtype.val:Ici B→ℝ)=id:=funext (fun i=>Subtype.ext (max_eq_right i.2))
  have co:Topology.IsCoinducing project:=.of_isOpen_preimage_iff_isOpen (fun W=>⟨fun hw=>by
    have hc:=hw.preimage (continuous_subtype_val (p:=fun x:ℝ=>x∈Ici B))
    rwa [←preimage_comp,pid,preimage_id] at hc,fun hw=>hw.preimage pr⟩)
  let _ :LocallyConnectedSpace (Ici B):=co.locallyConnectedSpace
  have op:IsOpen C:=(isOpen_lt continuous_const ch).connectedComponentIn
  have yp(z:unitInterval×Ici B):0≤y (X (G z)):=by
    rw [linear]
    exact mul_nonneg (bp.le.trans z.2.property) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le z.1.property.1)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left z.1.property.2 Real.pi_pos.le))
  by_contra! avoid
  have noR(z:unitInterval×Ici B)(zc:z∈C):(z.2:ℝ)≠B ∧ z.1≠0 ∧ z.1≠1:=by
    have a:=avoid z zc
    tauto
  have allδ(δ:ℝ)(dp:0<δ):H p≤δ*y (X (G p)):=by
    obtain ⟨Q,sharp⟩:=speed δ dp
    let T:=max (p.2:ℝ) Q+1
    have pT:(p.2:ℝ)≤T:=by dsimp [T];linarith only [le_max_left (p.2:ℝ) Q]
    have QT:Q≤T:=by dsimp [T];linarith only [le_max_right (p.2:ℝ) Q]
    let P:=materialPolarRectangle B T
    let K:=G '' (P∩closure C)
    have cp:IsCompact P:=material_polar_rectangles_are_compact B T (p.2.property.trans pT)
    have ck:IsCompact K:=(cp.inter_right isClosed_closure).image G.continuous
    let L:E3→L[ℝ]ℝ:=δ • y-h
    have bnd:∀q∈K,q∉interior K→0≤L (X q):=by
      rintro _ ⟨z,⟨zin,cl⟩,rfl⟩ rim
      change 0≤δ*y (X (G z))-H z
      by_cases hp:0<H z
      · have zc:z∈C:=a_positive_point_in_the_closure_of_a_material_nodal_component_belongs_to_it H positive cl hp
        have good:=noR z zc
        by_cases atEnd:(z.2:ℝ)=T
        · let arc:=fun a:unitInterval=>(a,z.2)
          have ca:Continuous arc:=continuous_id.prodMk continuous_const
          have nl:arc 0∉C:=fun hc=>(noR _ hc).2.1 rfl
          have nr:arc 1∉C:=fun hc=>(noR _ hc).2.2 rfl
          have outer:=an_actual_positive_nodal_component_missing_both_material_edges_has_the_semicircular_linear_barrier H arc ca p
            (bp.le.trans z.2.property) dp.le (sharp z.2 (atEnd.symm ▸ QT)) nl nr z.1 zc
          rw [linear]
          linarith only [outer]
        · exfalso
          have zt:(z.2:ℝ)<T:=lt_of_le_of_ne zin atEnd
          have l:0<(z.1:ℝ):=lt_of_le_of_ne z.1.property.1 (fun eq=>good.2.1 (Subtype.ext eq.symm))
          have r:(z.1:ℝ)<1:=lt_of_le_of_ne z.1.property.2 (fun eq=>good.2.2 (Subtype.ext eq))
          have internal:=inside T z (lt_of_le_of_ne z.2.property good.1.symm) zt l r
          exact rim (compact_nodal_restriction_of_an_injective_sheet_preserves_interior G.continuous.continuousOn inj.injOn cp op zin zc internal)
      · exact sub_nonneg.mpr ((le_of_not_gt hp).trans (mul_nonneg dp.le (yp z)))
    have pp:p∈C:=mem_connectedComponentIn positive
    have low:=every_proper_compact_material_piece_obeys_the_unanchored_affine_minimum_principle s L ck
      (material_polar_nodal_rectangle_image_is_proper B T (p.2.property.trans pT) G inj (closure C)) bnd (G p) ⟨p,⟨pT,subset_closure pp⟩,rfl⟩
    exact sub_nonneg.mp low
  let a:=y (X (G p))+1
  have ap:0<a:=by dsimp [a];linarith only [yp p]
  have hp:=allδ (H p/a) (div_pos positive ap)
  have eq:(H p/a)*a=H p:=div_mul_cancel₀ _ ap.ne'
  dsimp only [a] at eq
  nlinarith only [hp,eq,div_pos positive ap]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_nodal_component_on_a_true_exterior_half_plane_meets_its_material_boundary
