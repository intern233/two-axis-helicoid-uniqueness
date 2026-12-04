import TwoAxisHelicoid.PaperSameScaleMaterialDisksOnPrescribedPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped RealInnerProductSpace
def physicalPlaneDenseCenter {n:E3} (unit:‖n‖=1) (m:ℕ):E3:=
  concentrationPlaneInclusion unit (TopologicalSpace.denseSeq ℂ m)

theorem physicalPlaneDenseCenter_zero {n:E3} (unit:‖n‖=1) (m:ℕ):inner ℝ (physicalPlaneDenseCenter unit m) n=0:=
  (normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates unit) (TopologicalSpace.denseSeq ℂ m)).property

theorem physicalPlaneDenseCenter_covers_punctured_plane {n:E3} (unit:‖n‖=1)
    {x:E3} (xn:x≠0) (orth:inner ℝ x n=0):
    ∃m:ℕ,physicalPlaneDenseCenter unit m≠0 ∧ dist x (physicalPlaneDenseCenter unit m)<‖physicalPlaneDenseCenter unit m‖/4:=by
  let E:=normalReferencePlaneCoordinates unit
  let u:normalReferencePlane n:=⟨x,(normalReferencePlane_mem n _).mpr orth⟩
  let z:=E.symm u
  have zn:‖z‖=‖x‖:=E.symm.norm_map _
  have xp:0<‖x‖:=norm_pos_iff.mpr xn
  obtain ⟨m,close⟩:=Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq ℂ) z (‖x‖/10) (by positivity)
  have dist':dist x (physicalPlaneDenseCenter unit m)=dist z (TopologicalSpace.denseSeq ℂ m):=by
    change dist u (E (TopologicalSpace.denseSeq ℂ m))=dist (E.symm u) _
    rw [←E.dist_map (E.symm u) (TopologicalSpace.denseSeq ℂ m),E.apply_symm_apply]
  rw [←dist'] at close
  let v:=physicalPlaneDenseCenter unit m
  have tri:‖x‖≤‖v‖+dist x v:=by simpa only [←dist_zero_right,dist_comm x v,add_comm] using dist_triangle x v 0
  have pos:0<‖v‖:=by linarith only [tri,close,xp]
  exact ⟨m,norm_pos_iff.mp pos,by linarith only [tri,close,xp]⟩

/-- Only finitely many dense centers are requested on each primary row. -/
def equatorialSecondaryDiskEvent (s:PaperSurface) (a:ℕ→ℝ) {n:E3} (unit:‖n‖=1)
    (i:ℕ) (z:E3) (j:ℕ):Prop:=
  0<‖z‖→∀m:Fin (i+1),let v:=physicalPlaneDenseCenter unit m.val; v≠0→
    Nonempty (PhysicalPlanarDiskFamily (fun q=>(a j/‖z‖) • coordinateToEuclidean (s.position q))
       v unit (‖v‖/4) ‖z‖⁻¹ (i+2))

theorem equatorialSecondaryDiskEvent_eventually
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {n:E3} (unit:‖n‖=1)
    (rows:∀k:ℕ,∀z:E3,∀ᶠ j in (l:Filter ℕ), ‖z‖/2<‖centralHeightPlaneBase n z‖ → 0<‖z‖ →
      Nonempty (PhysicalPlanarDiskFamily (fun q=>(a j/‖z‖) • coordinateToEuclidean (s.position q))
        (‖z‖⁻¹ • centralHeightPlaneBase n z) unit (1/4) ‖z‖⁻¹ (k+2)))
    (i:ℕ) (z:E3):∀ᶠ j in (l:Filter ℕ),equatorialSecondaryDiskEvent s a unit i z j:=by
  by_cases zp:0<‖z‖
  · have one(m:Fin (i+1)):∀ᶠ j in (l:Filter ℕ),physicalPlaneDenseCenter unit m.val≠0→
        Nonempty (PhysicalPlanarDiskFamily (fun q=>(a j/‖z‖) • coordinateToEuclidean (s.position q))
          (physicalPlaneDenseCenter unit m.val) unit (‖physicalPlaneDenseCenter unit m.val‖/4) ‖z‖⁻¹ (i+2)):=by
      by_cases h:physicalPlaneDenseCenter unit m.val=0
      · exact Eventually.of_forall (fun _ hn=>False.elim (hn h))
      · exact (secondary_disk_rows_rescale_to_fixed_centers unit rows i (physicalPlaneDenseCenter_zero unit m.val) h zp).mono (fun _ h' _=>h')
    filter_upwards [Filter.eventually_all.mpr one] with j hj
    exact fun _ m=>hj m
  · exact Eventually.of_forall (fun _ p=>False.elim (zp p))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physicalPlaneDenseCenter_covers_punctured_plane
#print axioms TwoAxisHelicoid.Paper.equatorialSecondaryDiskEvent_eventually
