import TwoAxisHelicoid.PaperEveryFixedSpatialReturnOfAWideSecondarySlabCircleIsAnActualPointOfDivergingOriginalRescaledRiemannianAreaInAllOfItsSpatialNeighborhoods
import TwoAxisHelicoid.PaperIfAnOrderedRelativelyClosedHeightFiberHasNoFixedReturnThenBothInfiniteDirectionsOfEveryOrbitApproachItsTwoActualSlabFaces
import TwoAxisHelicoid.PaperStrictSpatialFibersOfAClosedMaterialSupportBetweenTwoHeightsAreRelativelyClosedAndEveryHeightLimitOnOneFiberIsTheExactSpatialLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff unitInterval ENNReal
/-- The alternatives are made in a single genuine bounded secondary slab.
Both tails in the nonfixed case start at the given point. Each successive
pair is joined by an actual analytic plaque lift of the given circle. -/
theorem the_genuine_circle_transport_of_a_wide_secondary_slab_has_either_an_interior_original_area_concentration_point_or_two_oriented_spatial_orbits_from_every_strict_mark_limiting_to_its_two_actual_faces
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∃k>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀C:ℝ,0≤C → (∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      ∀c:E3,H c=H lo → ∀r:ℝ,‖P lo-P c‖<r → H hi-H lo≤k*(r-‖P lo-P c‖) →
      ∀e:OrientationCircle ≃ₜ sphere (0:ℂ) 1,(∀u,P (γ u)=P c+r • (e ((u.val:ℝ):OrientationCircle):ℂ)) →
      let K:=fun u:I=>{x:E3|x∈L ∧ P x=P (γ u) ∧ H x∈Ioo (H lo) (H hi)}
      let turn:=fun x y:E3=>∃F:I→E3,Continuous F ∧ F 0=x ∧ F 1=y ∧
        (∀u,F u∈K u) ∧ FollowsActualProjectedLimitDiskGerms s p b D.l P F
      (∃x∈K 0,turn x x ∧ x∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (D.l:Filter ℕ)) ∨
      (∀x∈K 0,∃f g:ℕ→E3,f 0=x ∧ g 0=x ∧ (∀j,f j∈K 0 ∧ g j∈K 0) ∧
        ((∀j,turn (f j) (f (j+1)) ∧ turn (g (j+1)) (g j)) ∨ (∀j,turn (f (j+1)) (f j) ∧ turn (g j) (g (j+1)))) ∧
        StrictMono (H ∘ f) ∧ StrictAnti (H ∘ g) ∧
        Tendsto f atTop (𝓝 (γ 0+(H hi-H (γ 0)) • n)) ∧ Tendsto g atTop (𝓝 (γ 0))) := by
  classical
  intro o b Y Z S H P L here lo low hi high ordered
  obtain ⟨R,Rp,k,kp,area⟩:=a_fixed_point_of_a_wide_secondary_slab_circle_return_is_a_true_point_of_original_rescaled_riemannian_area_concentration_in_every_spatial_neighborhood D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨R',_,trans⟩:=transport_along_each_exterior_lipschitz_path_of_a_secondary_slab_is_a_height_order_preserving_bijection_between_its_true_strict_interior_spatial_fibers D nz wh flat normal p tp tz here lo low hi high ordered
  refine ⟨max R R',Rp.trans_le (le_max_left _ _),k,kp,?_⟩
  intro γ cγ ext C cp sp c ch r around enough circ circle K turn
  obtain ⟨T,ord,track⟩:=trans γ cγ (fun u=>⟨(ext u).1,(le_max_right _ _).trans_lt (ext u).2⟩) C cp sp
  have p0:P (γ 1)=P (γ 0):=by
    rw [circle 1,circle 0]
    change P c+r • (circ ((1:ℝ):OrientationCircle):ℂ)=P c+r • (circ ((0:ℝ):OrientationCircle):ℂ)
    simp only [AddCircle.coe_zero,AddCircle.coe_period]
  have ks:K 1=K 0:=by ext x;change (_ ∧ _=P (γ 1) ∧ _) ↔ (_ ∧ _=P (γ 0) ∧ _);rw [p0]
  let toBase:K 1 ≃ K 0:={toFun:=fun z=>⟨z.val,ks ▸ z.property⟩,invFun:=fun z=>⟨z.val,ks.symm ▸ z.property⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  let e:K 0 ≃ K 0:=T.trans toBase
  let H₀:=fun x:K 0=>H x.val
  have actual(x:K 0):turn x.val (e x).val:=track x
  obtain ⟨hi₀,_,spatial,closed⟩:=a_strict_spatial_fiber_of_a_closed_material_trace_is_sequentially_closed_at_every_interior_height_and_scalar_convergence_recovers_the_actual_spatial_limit (materialSetTrace_closed D.l (fun i=>range (Z i))) flat.1 (γ 0) (H lo) (H hi)
  by_cases fix:∃x:K 0,e x=x
  · left
    obtain ⟨x,fixed⟩:=fix
    have loop:turn x.val x.val:=by simpa only [fixed] using actual x
    refine ⟨x.val,x.property,loop,?_⟩
    obtain ⟨F,cf,start,finish,along,germ⟩:=loop
    exact area γ cγ (fun u=>⟨(ext u).1,(le_max_left _ _).trans_lt (ext u).2⟩) C cp sp c ch r around enough circ circle x.val x.property.1 x.property.2.1 x.property.2.2
      ⟨F,cf,start,finish,fun u=>(along u).2.1,germ⟩
  · right
    intro x hx
    let x₀:K 0:=⟨x,hx⟩
    obtain ⟨d,dir,f,g,f0,g0,next,back,up,down,fh,gh⟩:=on_a_relatively_closed_nonfixed_strict_height_fiber_the_two_opposite_orbits_from_each_mark_tend_to_both_slab_faces H₀ hi₀ e ord (fun x=>x.property.2.2) closed (fun x eq=>fix ⟨x,eq⟩) x₀
    refine ⟨fun i=>(f i).val,fun i=>(g i).val,congrArg Subtype.val f0,congrArg Subtype.val g0,fun i=>⟨(f i).property,(g i).property⟩,?_,up,down,spatial f (H hi) fh,?_⟩
    · rcases dir with same|same
      · left
        intro j
        change turn (f j).val (f (j+1)).val ∧ turn (g (j+1)).val (g j).val
        rw [next j,back j,same]
        exact ⟨actual _,by simpa only [e.apply_symm_apply] using actual (e.symm (g j))⟩
      · right
        intro j
        change turn (f (j+1)).val (f j).val ∧ turn (g j).val (g (j+1)).val
        rw [next j,back j,same]
        exact ⟨by simpa only [e.apply_symm_apply] using actual (e.symm (f j)),actual _⟩
    · have low:=spatial g (H lo) gh
      change Tendsto (fun i=>(g i).val) atTop (𝓝 (γ 0+(H lo-H (γ 0)) • n)) at low
      simpa only [(ext 0).1,sub_self,zero_smul,add_zero] using low
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_genuine_circle_transport_of_a_wide_secondary_slab_has_either_an_interior_original_area_concentration_point_or_two_oriented_spatial_orbits_from_every_strict_mark_limiting_to_its_two_actual_faces
