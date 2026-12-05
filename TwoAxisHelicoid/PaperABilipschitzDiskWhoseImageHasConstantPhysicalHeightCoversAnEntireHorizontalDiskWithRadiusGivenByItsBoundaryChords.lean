import TwoAxisHelicoid.PaperLipschitzLiftsOfConvergentTrueMaterialChartsGiveOpenParametersForTheSameLocallyUniformGeodesicPlaneLimit
import TwoAxisHelicoid.PaperSingleProperProjectionEnd

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

theorem a_continuous_injected_disk_contains_every_point_closer_to_its_center_than_its_entire_rim
    (f : ℂ→ℂ) {r d : ℝ} (rp : 0<r) (dp : 0<d)
    (cont : ContinuousOn f (closedBall 0 r)) (inj : InjOn f (ball 0 r))
    (rim : ∀z∈sphere (0:ℂ) r, d≤dist (f z) (f 0)) :
    ball (f 0) d ⊆ f '' ball 0 r := by
  let A := f '' ball 0 r
  let B := f '' closedBall 0 r
  let G : ball (0:ℂ) r → ℂ := fun z=>f z
  let e : ball (0:ℂ) r ≃ₜ ℂ := (cm1OpenDiskHomeomorphUnitBall rp).trans cm1BallHomeomorphComplex
  have cg : Continuous G := continuousOn_iff_continuous_domRestrict.mp (cont.mono ball_subset_closedBall)
  have ig : Injective G := fun u v eq=>Subtype.ext (inj u.property v.property eq)
  have oe := a_continuous_injection_of_the_complex_plane_is_an_open_embedding (G ∘ e.symm)
    (cg.comp e.symm.continuous) (ig.comp e.symm.injective)
  have op : IsOpen A := by
    have eq : G=(G ∘ e.symm) ∘ e := funext (fun z=>congrArg G (e.symm_apply_apply z).symm)
    have opG : IsOpenEmbedding G := eq ▸ oe.comp e.isOpenEmbedding
    have eqA : range G=A := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩;exact ⟨z,z.property,rfl⟩
      · rintro ⟨z,hz,rfl⟩;exact ⟨⟨z,hz⟩,rfl⟩
    exact eqA ▸ opG.isOpen_range
  have cl : IsClosed B := ((isCompact_closedBall _ _).image_of_continuousOn cont).isClosed
  have ab : A⊆B := image_mono ball_subset_closedBall
  apply (convex_ball (f 0) d).isPreconnected.subset_left_of_subset_union op cl.isOpen_compl
    (disjoint_left.mpr fun x hx out=>out (ab hx)) _ ⟨f 0,mem_ball_self dp,0,mem_ball_self rp,rfl⟩
  intro y hy
  by_cases member : y∈B
  · obtain ⟨z,inside,rfl⟩:=member
    rcases (mem_closedBall_zero_iff.mp inside).lt_or_eq with small|edge
    · exact Or.inl ⟨z,mem_ball_zero_iff.mpr small,rfl⟩
    · exact False.elim ((mem_ball.mp hy).not_ge (rim z (mem_sphere_zero_iff_norm.mpr edge)))
  · exact Or.inr member

/-- An embedded parameter disk of constant physical height fills the ambient
horizontal disk up to its lower boundary-chord distance. -/
theorem a_constant_height_true_disk_covers_all_coplanar_points_inside_its_lower_rim_chord
    (F : ℂ→E3) {n:E3} (un:‖n‖=1) {r d:ℝ} (rp:0<r) (dp:0<d)
    (cont:ContinuousOn F (closedBall 0 r)) (inj:InjOn F (ball 0 r))
    (flat:∀z∈closedBall (0:ℂ) r,inner ℝ (F z) n=inner ℝ (F 0) n)
    (rim:∀z∈sphere (0:ℂ) r,d≤dist (F z) (F 0))
    (y:E3)(same:inner ℝ y n=inner ℝ (F 0) n)(close:dist y (F 0)<d):
    ∃z∈ball (0:ℂ) r,F z=y := by
  let P:=concentrationPlaneProjection un
  let J:=concentrationPlaneInclusion un
  obtain ⟨pj,_,short,length⟩:=concentrationPlaneProjection_properties un
  have iso (v:E3)(per:inner ℝ v n=0):‖P v‖=‖v‖:=by
    have eq:J (P v)=v:=plane_projection_and_height_separate_points un (pj (P v))
      (((normalReferencePlane_mem n _).mp (normalReferencePlaneCoordinates un (P v)).property).trans per.symm)
    exact (length (P v)).symm.trans (congrArg norm eq)
  have sameDist(u v:E3)(he:inner ℝ u n=inner ℝ v n):dist (P u) (P v)=dist u v:=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact iso _ (by rw [inner_sub_left,he,sub_self])
  let f:=P ∘ F
  have cf:ContinuousOn f (closedBall 0 r):=P.continuous.comp_continuousOn cont
  have gi:InjOn f (ball 0 r):=by
    intro u hu v hv eq
    exact inj hu hv (plane_projection_and_height_separate_points un eq
      ((flat u (ball_subset_closedBall hu)).trans (flat v (ball_subset_closedBall hv)).symm))
  have size(z:ℂ)(hz:z∈sphere (0:ℂ) r):d≤dist (f z) (f 0):=by
    change d≤dist (P (F z)) (P (F 0))
    rw [sameDist _ _ (flat z (sphere_subset_closedBall hz))]
    exact rim z hz
  have cov:=a_continuous_injected_disk_contains_every_point_closer_to_its_center_than_its_entire_rim f rp dp cf gi size
  obtain ⟨z,hz,hit⟩:=cov (mem_ball.mpr ((sameDist y (F 0) same).trans_lt close))
  exact ⟨z,hz,plane_projection_and_height_separate_points un hit ((flat _ (ball_subset_closedBall hz)).trans same.symm)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_constant_height_true_disk_covers_all_coplanar_points_inside_its_lower_rim_chord
