import TwoAxisHelicoid.PaperEveryGivenFarOriginalMaterialMarkInOneFixedEquatorialWindowLiesOnAGenuineProperClosedEmbeddedOrderedSpiralAtItsPrescribedInteriorParameterAllTheWayToInfinity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- Every material mark in a bounded height slab, at every sufficiently
large physical radius, lies at a prescribed log-radius and within any
prescribed full phase interval of one actual outward-infinite spiral. -/
theorem every_far_point_in_any_bounded_original_height_slab_lies_at_any_chosen_radial_depth_and_within_any_full_phase_interval_of_a_true_infinite_original_ordered_spiral
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(un:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (B:ℝ)(turn:1≤B):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection un
    let T:=Icc (0:ℝ) B
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∀ζ>0,∀S≥1,∀ρ,∀ρ₁:1≤ρ,ρ≤S→∀A∈Icc (0:ℝ) (B-1),∀C:ℝ,
      ∃K>0,∀p:s.carrier,
      let c:=inner ℝ (X p) m
      let R:=‖X p-c • m‖
      let a:=ρ/R
      let Y:=fun q:s.carrier=>a • X q
      let H:=fun q:s.carrier=>inner ℝ (Y q) m
      |c|≤C → K<R → 0<a ∧ ∃t₀:T,t₀.val∈Ico A (A+1) ∧
      ∃F:C(Ici (1:ℝ) × T,s.carrier),F (⟨ρ,ρ₁⟩,t₀)=p ∧ IsClosedEmbedding F ∧ IsProperMap F ∧
        (∀(r:Ici (1:ℝ))(y:T),let p:=F (r,y)
          P (Y p)=r.val • orientationRay (y.val:OrientationCircle) ∧ |H p|≤8*ε*r.val ∧
          (r.val≤S→|H p|<ζ) ∧ p∈OriginalProjectionChartRegion (P ∘ Y) ∧
          surfaceCurvatureScale s.position p<ε*(a/r.val) ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)) ∧
        ((∀(r:Ici (1:ℝ))(y z:T),z.val=y.val+1→H (F (r,y))<H (F (r,z))) ∨
         (∀(r:Ici (1:ℝ))(y z:T),z.val=y.val+1→H (F (r,z))<H (F (r,y)))) ∧
        ∀τ>0,∃R:ℝ,∀(r:Ici (1:ℝ)),R<r.val→∀y:T,let p:=F (r,y)
          surfaceCurvatureScale s.position p<τ*(a/r.val) ∧ (‖N (X p)-m‖<τ ∨ ‖N (X p)+m‖<τ):=by
  intro X P T
  obtain ⟨η,ηp,all⟩:=through_each_prescribed_low_material_mark_on_a_sufficiently_far_original_fixed_window_there_is_a_genuine_proper_closed_embedded_ordered_spiral_which_keeps_that_mark_and_extends_to_infinity s normal un fixed B turn
  refine ⟨η,ηp,?_⟩
  intro ε eb ζ zp S s1 ρ ρ₁ ρS A aB C
  have ρp:0<ρ:=zero_lt_one.trans_le ρ₁
  obtain ⟨b,bp,δ,δp,go⟩:=all ε eb ζ zp S s1
  let d:=min δ (b/(|C|+1))
  have den:0 < abs C+1:=by linarith only [abs_nonneg C]
  have dp:0<d:=lt_min δp (div_pos bp den)
  refine ⟨ρ/d,div_pos ρp dp,?_⟩
  intro p c R a Y H bound far
  have Rp:0<R:=(div_pos ρp dp).trans far
  have ap:0<a:=div_pos ρp Rp
  have ad:a<d:=(div_lt_iff₀ Rp).mpr (by have h:=(div_lt_iff₀ dp).mp far;linarith only [h,mul_comm R d])
  have low:|H p|<b:=by
    change |inner ℝ (a • X p) m|<b
    rw [real_inner_smul_left,abs_mul,abs_of_pos ap]
    have h:= (lt_div_iff₀ den).mp (ad.trans_le (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left (bound.trans (by linarith only [le_abs_self C])) ap.le).trans_lt h
  let z:=P (X p)
  have Jx:concentrationPlaneInclusion un z=X p-c • m:=by
    change (((normalReferencePlaneCoordinates un) ((normalReferencePlaneCoordinates un).symm ((normalReferencePlane m).orthogonalProjectionOnto (X p))):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection un,fixedNormalProjection_apply]
    rfl
  have zn:‖z‖=R:=((concentrationPlaneProjection_properties un).2.2.2 z).symm.trans (congrArg norm Jx)
  have nz:z≠0:=norm_pos_iff.mp (zn ▸ Rp)
  let v:=AddCircle.equivIco (1:ℝ) A (planeOrientationDirection z)
  have eq:((v.val:ℝ):OrientationCircle)=planeOrientationDirection z:=AddCircle.coe_equivIco
  have vB:v.val∈Icc (0:ℝ) B:=⟨aB.1.trans v.property.1,by linarith only [v.property.2,aB.2]⟩
  let t₀:T:=⟨v.val,vB⟩
  have foot:P (Y p)=ρ • orientationRay (t₀.val:OrientationCircle):=by
    change P (a • X p)=ρ • orientationRay ((v.val:ℝ):OrientationCircle)
    rw [map_smul,eq,orientationRay_direction nz,zn,smul_smul]
    change (ρ/R) • z=(ρ*R⁻¹) • z
    rw [div_eq_mul_inv]
  refine ⟨ap,t₀,v.property,?_⟩
  exact go a ⟨ap,ad.trans_le (min_le_left _ _)⟩ ⟨ρ,ρ₁,ρS⟩ t₀ p low foot
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_far_point_in_any_bounded_original_height_slab_lies_at_any_chosen_radial_depth_and_within_any_full_phase_interval_of_a_true_infinite_original_ordered_spiral
