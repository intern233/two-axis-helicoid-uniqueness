import TwoAxisHelicoid.PaperEveryDistantLowPhysicalMaterialPointConnectsWithinItsOwnTransverseCylinderToAnActualZeroOfAxialHeight
import TwoAxisHelicoid.PaperRawHalfHeightNormalCone
import TwoAxisHelicoid.PaperCompleteOriginalAxesHaveExactChordPathsAndTheOtherAxisStaysFar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
/-- On the embedded surface as a subset of three-space, the actual two
horizontal coordinates supply the square radius of its regular cylinder,
and every far low point reaches height zero inside that cylinder. -/
theorem the_vertical_physical_surface_has_regular_zero_height_connections_in_its_actual_horizontal_cylinders
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3 → E3}(normal:IsGeometricUnitNormalField M N)
    (line:∀t:ℝ,t • e3∈s.image)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖ → κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) e3 • e3‖ → ‖N y-e3‖<ε ∨ ‖N y+e3‖<ε):
    ∃P:M → ℂ,Continuous P ∧ (∀p:M,‖P p‖^2=(p:E3) 0^2+(p:E3) 1^2) ∧
      (∀r:ℝ,∀ᶠ p:M in cocompact M,(p:E3) 2=0 → r≤‖P p‖) ∧
      ∃B>0,∃η>0,∀p:M,B≤‖P p‖ → |(p:E3) 2|≤η*‖P p‖ → 
        let C:={q:M|‖P q‖=‖P p‖ ∧ |(q:E3) 2|≤‖P p‖}
        p∈C ∧ (∀q∈C,(N q) 2≠0) ∧ ∃q∈connectedComponentIn C p,(q:E3) 2=0:=by
  let X:=coordinateToEuclidean ∘ s.position
  have closedX:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=closedX.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=X q:=rfl
  have mu:‖e3‖=1:=by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [e3,norm_coord_sq];norm_num
  let Q:=concentrationPlaneProjection mu
  let P:=fun p:M=>Q (p:E3)
  have height(v:E3):inner ℝ e3 v=v 2:=by rw [real_inner_comm];exact inner_e3 v
  have square(v:E3):‖Q v‖^2=v 0^2+v 1^2:=by
    have iso:‖Q v‖=‖fixedNormalProjection e3 v‖:=(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu v).1
    rw [iso,fixedNormalProjection_apply,projectedTangentVelocity,inner_e3]
    have e:v-v 2 • e3=coordinateToEuclidean ![v 0,v 1,0]:=by apply PiLp.ext;intro k;fin_cases k <;> simp [e3]
    rw [e,norm_coord_sq];simp
  refine ⟨P,Q.continuous.comp continuous_subtype_val,fun p=>square (p:E3),?_,?_⟩
  · intro r
    have closedM:IsClosed M:=hs ▸ closedX.isClosed_range
    have compact: IsCompact ((Subtype.val:M → E3) ⁻¹' closedBall 0 r):=closedM.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
    refine mem_cocompact.mpr ⟨_,compact,?_⟩
    intro p far zero
    have bigger:r<‖(p:E3)‖:=lt_of_not_ge (fun b=>far (mem_closedBall_zero_iff.mpr b))
    have x:‖(p:E3)‖^2=(p:E3) 0^2+(p:E3) 1^2+(p:E3) 2^2:=norm_coord_sq (WithLp.ofLp (p:E3))
    rw [zero,zero_pow (by decide :2≠0),add_zero,←square] at x
    exact bigger.le.trans (le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp x))
  · obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
    obtain ⟨B,bp,η,ep,actual⟩:=every_far_low_original_material_point_is_connected_to_zero_axial_height_on_its_own_regular_projection_cylinder s (N ∘ X) nc un orth mu line tilt
    refine ⟨B,bp,η,ep,?_⟩
    intro p far low C
    let q:=j.symm p
    have qp:j q=p:=j.apply_symm_apply _
    have eq:X q=(p:E3):=(jp q).symm.trans (congrArg Subtype.val qp)
    let V:={v:s.carrier|‖Q (X v)‖=‖P p‖ ∧ |inner ℝ e3 (X v)|≤‖P p‖}
    have props:q∈V ∧ (∀v∈V,inner ℝ e3 (N (X v))≠0) ∧ ∃v∈connectedComponentIn V q,inner ℝ e3 (X v)=0:=by
      have use:=actual q (by change B≤‖Q (X q)‖;rwa [eq]) (by change |inner ℝ e3 (X q)|≤η*‖Q (X q)‖;rwa [eq,height])
      let Vq:= {v:s.carrier|‖Q (X v)‖=‖Q (X q)‖ ∧ |inner ℝ e3 (X v)|≤‖Q (X q)‖}
      change q∈Vq ∧ (∀v∈Vq,inner ℝ e3 (N (X v))≠0) ∧ ∃v∈connectedComponentIn Vq q,inner ℝ e3 (X v)=0 at use
      have vv:Vq=V:=by dsimp only [Vq,V,P];rw [eq]
      rwa [vv] at use
    have inC:j '' V⊆C:=by
      rintro _ ⟨v,hv,rfl⟩
      change ‖Q (j v:E3)‖=‖P p‖ ∧ |(j v:E3) 2|≤‖P p‖
      rw [jp,←height (X v)];exact hv
    refine ⟨qp ▸ inC (mem_image_of_mem j props.1),?_,?_⟩
    · intro x hx
      let v:=j.symm x
      have xv:X v=(x:E3):=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply x))
      have vv:v∈V:=by change ‖Q (X v)‖=‖P p‖ ∧ |inner ℝ e3 (X v)|≤‖P p‖;rwa [xv,height]
      have nz:=props.2.1 v vv
      rwa [xv,height] at nz
    · obtain ⟨v,vv,zero⟩:=props.2.2
      have transported:=connectedComponentIn_mono _ inC (j.continuous.continuousOn.mapsTo_connectedComponentIn props.1 vv)
      refine ⟨j v,qp ▸ transported,?_⟩
      rw [jp,←height];exact zero
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_vertical_physical_surface_has_regular_zero_height_connections_in_its_actual_horizontal_cylinders
