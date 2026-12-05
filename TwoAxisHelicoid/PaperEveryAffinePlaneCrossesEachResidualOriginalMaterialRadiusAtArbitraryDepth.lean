import TwoAxisHelicoid.PaperAntipodalRadialDirectionsForceAllTransverseAffinePlaneCrossings
import TwoAxisHelicoid.PaperEveryIdealAngleHasTheFullExactSignedOriginalLatitudeRange
import TwoAxisHelicoid.PaperResidualActualDirectionsAndNormalsOnOneExactMaterialRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- All original affine planes, without a countability restriction on
directions or heights, meet every terminal portion of each material
radius in a single residual family for an unfillable two-axis end. -/
theorem every_original_affine_plane_meets_each_residual_straight_material_radius_arbitrarily_deep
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
    ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,∀U:E3≃ₗᵢ[ℝ]E3,∀t:ℝ,
      ExactPhysicalHeightOnEveryTerminalRadius d w U t:=by
  classical
  let _:CompleteSpace (RoundEndIdealCircle r):=(show IsClosed {z:ℂ|‖z‖=r} from isClosed_eq continuous_norm continuous_const).completeSpace_coe
  obtain ⟨m,g,u,v,axis,_,_,_,fiber⟩:=no_fill_every_single_ideal_angle_forces_all_exact_signed_original_latitudes
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  have unit:‖m‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot]
    rcases axis with e|e <;> rw [e] <;> norm_num [e1,e3,dotProduct,Fin.sum_univ_three]
  let A:=(fun U:E3≃ₗᵢ[ℝ]E3=>∀v:E3,‖v‖=1→inner ℝ v m=0→(U v) 2=0)
  let U₀:E3≃ₗᵢ[ℝ]E3:=if ex:∃U,A U then ex.choose else LinearIsometryEquiv.refl ℝ E3
  obtain ⟨G,gd,de,primary⟩:=a_residual_family_of_material_radii_attains_all_real_heights_in_countably_many_original_frames
    s hs j jp normal hS d rp rr atlas target cofinal u (fun _:Unit=>U₀)
  obtain ⟨_,_,_,_,J,jg,jd,maximal⟩:=residual_ideal_angles_realize_the_entire_joint_fiber_on_the_single_exact_material_radius
    s normal j jp d rp rr target u cofinal
  refine ⟨G∩J,gd.inter jg,de.inter_of_Gδ gd jg jd,?_⟩
  intro w gw U t
  by_cases axial:A U
  · have existsA:∃V,A V:=⟨U,axial⟩
    have a₀:A U₀:=by simpa [U₀,existsA] using existsA.choose_spec
    obtain ⟨nz₀,law₀⟩:=frame_annihilating_the_unit_equator_is_a_nonzero_multiple_of_axial_height unit U₀ a₀
    obtain ⟨nz,law⟩:=frame_annihilating_the_unit_equator_is_a_nonzero_multiple_of_axial_height unit U axial
    intro h rh
    obtain ⟨c,rc,ch,ok,hit⟩:=(primary w gw.1 () (t*(U₀ m) 2/(U m) 2)) h rh
    let X:E3:=d.symm (roundIdealRadialPoint w c)
    have ht:(U₀ X) 2=t*(U₀ m) 2/(U m) 2:=hit
    rw [law₀,eq_div_iff nz] at ht
    refine ⟨c,rc,ch,ok,?_⟩
    change (U X) 2=t
    rw [law]
    apply (mul_right_inj' nz₀).mp
    calc (U₀ m) 2*(inner ℝ X m*(U m) 2) = inner ℝ X m*(U₀ m) 2*(U m) 2:=by ring
         _ = _:=by rw [ht];ring
  · have witness:∃x:E3,‖x‖=1 ∧ inner ℝ x m=0 ∧ (U x) 2≠0:=by simpa only [A,not_forall,exists_prop,not_imp] using axial
    obtain ⟨x,xn,orth,neq⟩:=witness
    have see(y:E3)(yn:‖y‖=1)(yc:inner ℝ y m=0):TrueSpatialDirectionOnOneMaterialRadius d w y:=by
      obtain ⟨n,mem⟩:=((fiber w).1 y yn yc).1
      obtain ⟨c,p,cs,cl,far,lim⟩:=(maximal w gw.2 (y,n)).mp mem
      have pos(i:ℕ):coordinateToEuclidean (s.position (p i))=(d.symm (roundIdealRadialPoint w (c i)):E3):=by
        rw [←(cs i).2.2.2,d.left_inv (cs i).2.2.1,jp]
      refine ⟨c,fun i=>(cs i).1,cl,?_,?_⟩
      · simpa only [Function.comp_apply,pos] using far
      · have dir:=(continuous_fst.tendsto (y,n)).comp lim
        simpa only [Function.comp_def,physicalDirectionGaussPair,pos] using dir
    exact opposite_true_radial_directions_force_all_transverse_original_affine_heights d rp rr target w U
      (see x xn orth) (see (-x) (by simpa only [norm_neg] using xn) (by rw [inner_neg_left,orth,neg_zero])) neq t
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_affine_plane_meets_each_residual_straight_material_radius_arbitrarily_deep
