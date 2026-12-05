import TwoAxisHelicoid.PaperTheSignedHeightOfTheWholeActualSemicircularSheetIsBoundedOnOneSide
import TwoAxisHelicoid.PaperTheSameOriginalAngularStripHasUniformlySublinearHeightOnItsEntireSector
import TwoAxisHelicoid.PaperNonfillableOriginalSurfacesLiftEveryFixedEquatorialPathFromAllMaterialSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix Complex
open scoped Topology RealInnerProductSpace unitInterval Manifold ContDiff
/-- Directly from the nonfillable original two-axis geometry, one of the
two signed axial heights is bounded below on an entire injective material
graph over the exterior upper half-plane. Its initial ray is the actual
transverse straight line, and its opposite boundary has strict height sign. -/
theorem a_nonfillable_original_two_axis_surface_has_a_true_half_plane_graph_with_uniformly_one_sided_physical_height
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(m u:E3)(P:E3→L[ℝ]ℂ)(B:ℝ),(m=e1 ∨ m=e3) ∧ 0<B ∧
      (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ inner ℝ m u=0 ∧ P u=1 ∧
      ∃G:C(unitInterval×Ici B,s.carrier),Injective G ∧
        (∀r:Ici B,X (G (0,r))=(r:ℝ) • u) ∧
        (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) ∧
        ((∀r:Ici B,0< inner ℝ m (X (G (1,r)))) ∧ (∃b:ℝ,∀t r,b≤ inner ℝ m (X (G (t,r)))) ∨
         (∀r:Ici B,inner ℝ m (X (G (1,r)))<0) ∧ (∃b:ℝ,∀t r,inner ℝ m (X (G (t,r)))≤b)):=by
  intro X
  obtain ⟨m,axis,_,flat,_⟩:=one_actual_axis_has_unconditional_off_cone_flatness_and_sublinear_original_conjugates s hs normal hS no horizontal vertical
  have mu:‖m‖=1:=by rcases axis with rfl|rfl <;> norm_num [EuclideanSpace.norm_eq,e1,e3,Fin.sum_univ_three]
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,R≤‖X p‖→κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→
      ‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε:=by
    intro κ kp ε ep
    obtain ⟨R,rp,control⟩:=flat κ kp ε ep
    exact ⟨R,rp,fun p big cone=>(control p big cone).2⟩
  obtain ⟨u,P,_,pu,iso,_,strips⟩:=the_actual_transverse_ray_has_jointly_embedded_angular_strips_with_no_zero_height_at_any_nonzero_half_turn s (N ∘ X) nc unit orth horizontal vertical axis mu tilt
  have hu:inner ℝ m u=0:=by
    by_contra hn
    have ap:=abs_pos.mpr hn
    obtain ⟨D,dp,F,_,start,small,_,_⟩:=strips Real.pi Real.pi_ne_zero (|inner ℝ m u|/2) (half_pos ap)
    let d:Ici D:=⟨D,show D≤D from le_rfl⟩
    have bound:|inner ℝ m (X (F (0,d)))|≤(|inner ℝ m u|/2)*D:=(small 0 d).2.1
    have sd:X (F (0,d))=D • u:=start d
    rw [sd,real_inner_smul_right,abs_mul,abs_of_pos dp] at bound
    have less:=mul_lt_mul_of_pos_right (show (|inner ℝ m u|)/2 < (|inner ℝ m u|) by linarith only [ap]) dp
    linarith only [bound,less,mul_comm D (abs (inner ℝ m u))]
  obtain ⟨B,bp,G,ig,start,good,nonzero,_⟩:=strips Real.pi Real.pi_ne_zero 1 zero_lt_one
  refine ⟨m,u,P,B,axis,bp,iso,hu,pu,G,ig,start,fun t r=>(good t r).1,?_⟩
  have zero(r:Ici B):inner ℝ m (X (G (0,r)))=0:=by rw [show X (G (0,r))=(r:ℝ) • u from start r,real_inner_smul_right,hu,mul_zero]
  have data(t:unitInterval)(r:Ici B):P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
      |inner ℝ m (X (G (t,r)))|≤(r:ℝ) ∧ inner ℝ m (N (X (G (t,r))))≠0:=
    ⟨(good t r).1,by simpa only [one_mul] using (good t r).2.1,(good t r).2.2⟩
  have nonzero1:=nonzero (1:unitInterval) (by norm_num) (by simp)
  rcases a_nonzero_true_material_half_turn_height_has_one_strict_sign_on_the_entire_ray s m G 1 nonzero1 with pos|neg
  · refine Or.inl ⟨pos,?_⟩
    exact the_signed_height_of_a_true_semicircular_material_sheet_is_bounded_below_on_the_whole_half_plane s (N ∘ X) nc unit orth mu tilt P iso (innerSL ℝ m) (fun _=>rfl) bp G data (fun r=>⟨(zero r).ge,(pos r).le⟩)
  · refine Or.inr ⟨neg,?_⟩
    obtain ⟨b,lower⟩:=the_signed_height_of_a_true_semicircular_material_sheet_is_bounded_below_on_the_whole_half_plane s (N ∘ X) nc unit orth mu tilt P iso (-(innerSL ℝ m)) (fun v=>abs_neg _) bp G data
      (fun r=>⟨by change 0≤ -(inner ℝ m (X (G (0,r))));rw [zero,neg_zero],neg_nonneg.mpr (neg r).le⟩)
    exact ⟨-b,fun t r=>by have h:=lower t r; change b≤ -(inner ℝ m (X (G (t,r)))) at h; linarith only [h]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonfillable_original_two_axis_surface_has_a_true_half_plane_graph_with_uniformly_one_sided_physical_height
