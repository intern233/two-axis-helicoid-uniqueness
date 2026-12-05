import TwoAxisHelicoid.PaperAtEachSingularityAllNearbyHorizontalHighCurvatureCopiesHaveShortPhysicalPaths
import TwoAxisHelicoid.PaperPhysicalAxialTurnPreservesConnectedSections
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

theorem the_genuine_material_axial_half_turn_preserves_curvature_and_swaps_the_axis_complement_sides
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3):
    ∃F:s.carrier≃ₜs.carrier,Involutive F ∧
      (∀p:s.carrier,coordinateToEuclidean (s.position (F p))=trueMaterialAxisHalfTurn m (coordinateToEuclidean (s.position p))) ∧
      (∀(a:ℝ),0<a → ∀p:s.carrier,surfaceCurvatureScale (fun u=>a • s.position u) (F p)=surfaceCurvatureScale (fun u=>a • s.position u) p) ∧
      (∀p∈s.axisComplement,F p∉connectedComponentIn s.axisComplement p):=by
  obtain ⟨f,g,fi,gi,fx,gz,_,fc,gc⟩:=paper_two_axis_curvature_halfTurn_invariance s horizontal vertical
  obtain ⟨_,_,u,v,_,_,_,_,_,_,_,_,ux,vz,us,vs,_⟩:=paper_axis_component_halfTurn_actions s horizontal vertical
  have sameF(p:s.carrier):f p=u p:=s.closedEmbedding.injective ((fx p).trans (ux p).symm)
  have sameG(p:s.carrier):g p=v p:=s.closedEmbedding.injective ((gz p).trans (vz p).symm)
  rcases axis with rfl|rfl
  · refine ⟨f,fi,?_,fc,fun p pn=>sameF p ▸ us p pn⟩
    intro p;rw [fx,show trueMaterialAxisHalfTurn e1=halfTurnX_E3 by simp [trueMaterialAxisHalfTurn]];rfl
  · have sep:e3≠e1:=by intro eq;have h:=congrArg (fun x:E3=>x 0) eq;norm_num [e3,e1] at h
    refine ⟨g,gi,?_,gc,fun p pn=>sameG p ▸ vs p pn⟩
    intro p;rw [gz,show trueMaterialAxisHalfTurn e3=halfTurnZ_E3 by simp [trueMaterialAxisHalfTurn,sep]];rfl

theorem a_true_axis_half_turn_chord_is_perpendicular {m:E3}(axis:m=e1 ∨ m=e3)(unit:‖m‖=1)(y:E3):
    inner ℝ (trueMaterialAxisHalfTurn m y-y) m=0:=by
  obtain ⟨_,_,form,_,_⟩:=true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis
  rw [form,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  ring

theorem short_original_physical_path_has_a_short_prefix
    {M:Type*}[TopologicalSpace M]{X:M→E3}{p q:M}{R:ℝ}(γ:Path p q)(k:ℝ≥0)(size:(k:ℝ)≤R)
    (lip:LipschitzWith k (X ∘ γ))(t:unitInterval):HasShortPhysicalPath X p (γ t) R:=by
  let h:unitInterval→unitInterval:=fun s=>s*t
  have hc:Continuous h:=continuous_id.mul continuous_const
  let path:Path p (γ t):=⟨⟨fun s=>γ (h s),γ.continuous.comp hc⟩,by simp [h],by simp [h]⟩
  refine ⟨path,k,size,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  change dist (X (γ (h u))) (X (γ (h v)))≤_
  apply (lip.dist_le_mul (h u) (h v)).trans
  apply mul_le_mul_of_nonneg_left _ k.coe_nonneg
  change |(u:ℝ)*t-(v:ℝ)*t|≤|(u:ℝ)-v|
  rw [←sub_mul,abs_mul,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (abs_nonneg _) t.property.2

theorem short_path_to_a_side_swapping_image_meets_one_true_axis
    (s:PaperSurface){X:s.carrier→E3}{F:s.carrier→s.carrier}
    (swap:∀p∈s.axisComplement,F p∉connectedComponentIn s.axisComplement p){q:s.carrier}{R:ℝ}
    (short:HasShortPhysicalPath X q (F q) R):
    ∃v:s.carrier,v∉s.axisComplement ∧ HasShortPhysicalPath X q v R:=by
  obtain ⟨γ,k,sz,lip⟩:=short
  by_cases h:∀t:unitInterval,γ t∈s.axisComplement
  · have sub:range γ⊆s.axisComplement:=by rintro _ ⟨t,rfl⟩;exact h t
    have qin:q∈s.axisComplement:=by simpa using h 0
    have conn:=isPreconnected_range γ.continuous
    exact (swap q qin (conn.subset_connectedComponentIn (show q∈range γ from ⟨0,γ.source⟩) sub ⟨1,γ.target⟩)).elim
  · push Not at h
    obtain ⟨t,off⟩:=h
    exact ⟨γ t,off,short_original_physical_path_has_a_short_prefix γ k sz lip t⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_genuine_material_axial_half_turn_preserves_curvature_and_swaps_the_axis_complement_sides
#print axioms TwoAxisHelicoid.Paper.short_path_to_a_side_swapping_image_meets_one_true_axis

