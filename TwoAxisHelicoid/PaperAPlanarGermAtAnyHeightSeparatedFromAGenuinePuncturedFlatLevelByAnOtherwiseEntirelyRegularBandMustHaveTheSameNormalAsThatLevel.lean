import TwoAxisHelicoid.PaperAnyTwoActualPlanarGermsOfTheSameTranslatedOriginalSequenceMeetingAtASpatialPointHaveParallelUnitNormals
import TwoAxisHelicoid.PaperEveryActualFlatGermSpreadsOverEachPreconnectedPartOfItsAffinePlaneWhereTheMovingOriginalSurfacesHaveTrueLocalCurvatureBounds
import TwoAxisHelicoid.PaperTwoAffinePlanesMeetOffOrigin

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval

/-- A sloping putative plane can be continued along a straight segment
to a regular point of the punctured bounding plane. The common-index
minimal disks there force the two planes to be parallel. -/
theorem every_actual_flat_germ_across_a_regular_band_from_an_entire_punctured_flat_level_has_that_levels_unoriented_normal
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(bp:∀i,0<b i)
    {m n:E3}(mu:‖m‖=1)(nu:‖n‖=1)(x o:E3)(distinct:inner ℝ n x≠inner ℝ n o) :
    let H:=fun v:E3=>inner ℝ n v
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    (∀y:E3,H y∈uIcc (H x) (H o) → (H y=H o→y≠o) →
      ∃r>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (coordinateToEuclidean (Y i p)) y<r → surfaceCurvatureScale (Y i) p≤B) →
    (∀y:E3,y≠o→H y=H o→HasCenteredOriginalFlatGerm s q b l n (H o) y) →
    HasCenteredOriginalFlatGerm s q b l m (inner ℝ m x) x → n=m ∨ n= -m := by
  intro H Y reg base seed
  by_contra different
  have crossing:∃v:E3,inner ℝ v m=0 ∧ inner ℝ v n≠0:=by
    by_contra! no
    let T:=concentrationPlaneInclusion mu
    have inj:Injective T:=fun u v eq=>by
      simpa only [T,(concentrationPlaneProjection_properties mu).1] using congrArg (concentrationPlaneProjection mu) eq
    have ort(v:ℂ):inner ℝ (T v) m=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates mu v).property
    exact different (regular_plane_unit_normal_choices inj mu nu ort (fun v=>no _ (ort v)))
  obtain ⟨v,tan,transv⟩:=crossing
  obtain ⟨w,nw,wm,wn⟩:=affine_planes_meet_off_origin_of_transverse_direction 0 (x-o) m n v mu tan transv
  let y:=w+o
  have yo:y≠o:=fun eq=>nw (by simpa only [y,add_eq_right] using eq)
  have ym:inner ℝ m y=inner ℝ m x:=by
    rw [real_inner_comm y m,real_inner_comm x m,show y=w+o from rfl,inner_add_left,wm,inner_sub_left,sub_add_cancel]
  have yn:H y=H o:=by
    rw [inner_zero_left] at wn
    dsimp only [H,y]
    rw [inner_add_right,real_inner_comm w n,wn,zero_add]
  let γ:=fun t:unitInterval=>(1-(t:ℝ)) • x+(t:ℝ) • y
  have cg:Continuous γ:=((continuous_const.sub continuous_subtype_val).smul continuous_const).add (continuous_subtype_val.smul continuous_const)
  have g0:γ 0=x:=by simp [γ]
  have g1:γ 1=y:=by simp [γ]
  have cm(t:unitInterval):inner ℝ m (γ t)=inner ℝ m x:=by
    dsimp only [γ]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ym];ring
  have ch(t:unitInterval):H (γ t)=(1-(t:ℝ))*H x+(t:ℝ)*H o:=by
    change inner ℝ n (_+_)=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rw [show inner ℝ n y=H o from yn]
  have window(z:E3)(hz:z∈range γ):∃r>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (Y i p)) z<r→surfaceCurvatureScale (Y i) p≤B:=by
    obtain ⟨t,rfl⟩:=hz
    apply reg _
    · rw [ch]
      exact (convex_uIcc (H x) (H o)) left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
    · intro eq
      have mult:(1-(t:ℝ))*(H x-H o)=0:=by rw [ch] at eq;nlinarith only [eq]
      have num:(t:ℝ)=1:=by linarith only [(mul_eq_zero.mp mult).resolve_right (sub_ne_zero.mpr distinct)]
      have t1:t=1:=Subtype.ext num
      rwa [t1,g1]
  have atx:x∈range γ:=⟨0,g0⟩
  have aty:y∈range γ:=⟨1,g1⟩
  have gm:=one_true_planar_germ_propagates_through_every_preconnected_portion_of_its_affine_plane_where_the_translated_original_material_has_local_curvature_bounds s q b l bp mu (inner ℝ m x) (range γ) (isPreconnected_range cg) (by rintro _ ⟨t,rfl⟩;exact cm t) window atx seed y aty
  exact different (two_genuine_flat_germs_on_the_same_translated_original_sequence_meeting_at_one_point_have_parallel_unit_normals bp mu nu gm (base y yo yn))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_flat_germ_across_a_regular_band_from_an_entire_punctured_flat_level_has_that_levels_unoriented_normal
