import TwoAxisHelicoid.PaperTheDegreeOnAFixedOuterCircleCountsAllInteriorWindingsWithoutAssumingAGlobalExtensionOfThePhase
import TwoAxisHelicoid.PlaneOrientationLocalConstancy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

/-- Filling a material hole with an actual plane homeomorphism changes the
boundary degree by at most one. All regular positive fibers in the analytic
annulus count on the same side. -/
theorem the_outer_winding_plus_one_bounds_the_number_of_positive_fibers_outside_a_homeomorphically_capped_material_hole
    {R:ℝ}(rp:0<R)(U:Set ℂ)(op:IsOpen U)(small:closure U⊆ball 0 R)
    (F:ℂ→ℂ)(H:ℂ≃ₜℂ)(w:ℂ)(glue:EqOn H F (frontier U))
    (cf:ContinuousOn F (closedBall 0 R \ U))(Z:Finset ℂ)
    (zeros:∀p∈closedBall 0 R,p∉U→(p∈Z ↔ F p=w))
    (locs:∀p∈Z,‖p‖<R ∧ p∉closure U ∧ HasPlaneOrientationAt F p 1)
    {deg:ℤ}(out:HasOrientationCircleDegree (fun a=>planeOrientationDirection (F (R • orientationRay a)-w)) deg):
    (Z.card:ℤ)≤deg+1:=by
  classical
  let G:=U.piecewise (H:ℂ→ℂ) F
  have gc:ContinuousOn G (closedBall 0 R):=ContinuousOn.piecewise
    (fun _ hx=>glue hx.2) H.continuous.continuousOn (by
      rw [op.isClosed_compl.closure_eq]
      exact cf.mono (fun _ h=>⟨h.1,h.2⟩))
  let v:=H.symm w
  obtain ⟨sgn,sign,homeo⟩:=openPartialHomeomorph_orientation_sign H.toOpenPartialHomeomorph (p:=v) (by trivial)
  let S:=if v∈U then insert v Z else Z
  let d:=fun p:ℂ=>if p∈U then sgn else (1:ℤ)
  let A:=fun z=>planeOrientationDirection (G z-w)
  have memb(p:ℂ):p∈S ↔ p∈Z ∨ (p=v ∧ v∈U):=by
    by_cases h:v∈U <;> simp [S,h,or_comm]
  have vz(vh:v∈U):v∉Z:=fun h=>(locs _ h).2.1 (subset_closure vh)
  have inB(p:ℂ)(hm:p∈S):‖p‖<R:=by
    rcases (memb _).mp hm with h|⟨rfl,h⟩
    · exact (locs _ h).1
    · exact mem_ball_zero_iff.mp (small (subset_closure h))
  have roots(p:ℂ)(hp:p∈closedBall 0 R):p∈S ↔ G p=w:=by
    rw [memb]
    by_cases h:p∈U
    · rw [show G p=H p from Set.piecewise_eq_of_mem _ _ _ h]
      have nz:p∉Z:=fun hz=>(locs _ hz).2.1 (subset_closure h)
      simp only [nz,false_or]
      constructor
      · rintro ⟨rfl,_⟩
        exact H.apply_symm_apply w
      · intro e
        exact ⟨H.injective (e.trans (H.apply_symm_apply w).symm),by simpa [v,←e] using h⟩
    · rw [show G p=F p from Set.piecewise_eq_of_notMem _ _ _ h]
      have no:¬(p=v ∧ v∈U):=fun ⟨eq,inc⟩=>h (eq ▸ inc)
      simpa only [no,or_false] using zeros p hp h
  have localW(p:ℂ)(hp:p∈S):HasLocalWinding A p (d p):=by
    rcases (memb _).mp hp with z|⟨rfl,u⟩
    · obtain ⟨inside,outside,wind⟩:=locs _ z
      have eq:=((zeros _ (mem_closedBall_zero_iff.mpr inside.le) (fun h=>outside (subset_closure h))).mp z)
      rw [show d p=1 by simp [d,show p∉U from fun h=>outside (subset_closure h)]]
      have old:HasLocalWinding (fun x=>planeOrientationDirection (F x-w)) p 1:=by
        rw [←eq]
        exact wind
      apply old.congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with x hx
      change planeOrientationDirection (U.piecewise (H:ℂ→ℂ) F x-w)=_
      rw [Set.piecewise_eq_of_notMem _ _ _ (fun h=>hx (subset_closure h))]
    · rw [show d v=sgn by simp [d,u]]
      have old:HasLocalWinding (fun x=>planeOrientationDirection (H x-w)) v sgn:=by
        change HasPlaneOrientationAt (H:ℂ→ℂ) v sgn at homeo
        have eq:H v=w:=H.apply_symm_apply w
        rw [←eq]
        exact homeo
      apply old.congr
      filter_upwards [op.mem_nhds u] with x hx
      change planeOrientationDirection (U.piecewise (H:ℂ→ℂ) F x-w)=_
      rw [Set.piecewise_eq_of_mem _ _ _ hx]
  have cont:ContinuousOn A (closedBall 0 R \ (S:Set ℂ)):=by
    intro z hz
    have cw:ContinuousWithinAt (fun x=>G x-w) (closedBall 0 R \ (S:Set ℂ)) z:=
      ((gc.mono sdiff_subset).continuousWithinAt hz).sub continuousWithinAt_const
    exact (planeOrientationDirection_continuousAt (sub_ne_zero.mpr (fun e=>hz.2 ((roots z hz.1).mpr e)))).comp_continuousWithinAt (f:=fun x=>G x-w) cw
  have bound:=the_outer_circle_counts_all_material_indices_inside_its_own_closed_disk rp S A d inB cont localW
  have same(a:OrientationCircle):A (R • orientationRay a)=planeOrientationDirection (F (R • orientationRay a)-w):=by
    have outside:R • orientationRay a∉U:=by
      intro h
      have lt:=mem_ball_zero_iff.mp (small (subset_closure h))
      simp [Real.norm_of_nonneg rp.le] at lt
    change planeOrientationDirection (U.piecewise (H:ℂ→ℂ) F _-w)=_
    rw [Set.piecewise_eq_of_notMem _ _ _ outside]
  simp only [same] at bound
  have total:=bound.unique out
  have ones:∑p∈Z,d p=(Z.card:ℤ):=by
    calc
      _ = ∑ _p∈Z,(1:ℤ):=Finset.sum_congr rfl (fun p h=>by simp [d,show p∉U from fun inc=>(locs p h).2.1 (subset_closure inc)])
      _ = _:=by simp
  by_cases h:v∈U
  · rw [show S=insert v Z by simp [S,h],Finset.sum_insert (vz h),ones,show d v=sgn by simp [d,h]] at total
    rcases sign with eq|eq <;> omega
  · rw [show S=Z by simp [S,h],ones] at total
    omega

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_outer_winding_plus_one_bounds_the_number_of_positive_fibers_outside_a_homeomorphically_capped_material_hole
