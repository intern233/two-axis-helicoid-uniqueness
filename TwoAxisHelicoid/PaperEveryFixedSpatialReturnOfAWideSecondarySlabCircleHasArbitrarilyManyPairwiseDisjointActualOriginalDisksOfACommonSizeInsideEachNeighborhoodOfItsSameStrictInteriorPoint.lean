import TwoAxisHelicoid.PaperAClosedCanonicalSpatialReturnAroundALargeSecondarySlabCircleForcesUnboundedOrderedOriginalFiberMultiplicityAtItsVerySameInteriorPoint
import TwoAxisHelicoid.PaperEveryStrictSecondarySlabSeedOfTheFarExteriorCarriesAnOriginalGraphOverACommonDiskInsideEveryPrescribedPhysicalBallAroundItsLimit
import TwoAxisHelicoid.PaperAnArbitraryNumberOfOriginalMarksCoalescingOnOneExactProjectedFiberAndUniformThroughMarkContinuationForceThatManyPairwiseDisjointSectionsAcrossOneWholeDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- The common projected radius is chosen before the sheet count. The sheets
are actual disjoint material disks lying in the requested open spatial ball. -/
theorem a_fixed_point_of_a_wide_secondary_slab_circle_return_is_an_infinite_sheet_point_over_a_fixed_disk_inside_every_arbitrarily_small_spatial_ball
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
      ∀x∈L,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) →
      (∃F:I→E3,Continuous F ∧ F 0=x ∧ F 1=x ∧ (∀u,P (F u)=P (γ u)) ∧ FollowsActualProjectedLimitDiskGerms s p b D.l P F) →
      ∀ε>0,∃ρ>0,∀N:ℕ,∀ᶠ i in (D.l:Filter ℕ),∃g:Fin N→ℂ→s.carrier,
        Pairwise (Disjoint on (fun j=>g j '' ball (P x) ρ)) ∧
        ∀j,ContinuousOn (g j) (ball (P x) ρ) ∧ ∀z∈ball (P x) ρ,
          P (Z i (g j z))=z ∧ Z i (g j z)∈ball x ε ∩ H ⁻¹' Ioo (H lo) (H hi) := by
  classical
  intro o b Y Z S H P L here lo low hi high ordered
  let _:Nonempty s.carrier:=⟨core⟩
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨R,Rp,k,kp,points⟩:=a_fixed_point_of_a_wide_secondary_slab_spatial_circle_return_has_unbounded_strictly_ordered_original_material_multiplicity_on_its_own_exact_fiber D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨r₀,_,patch⟩:=every_original_mark_of_a_strict_point_in_the_secondary_slab_exterior_generates_a_uniform_projected_material_disk_inside_any_prescribed_spatial_ball_around_that_point D nz wh flat normal p tp tz here lo low hi high ordered
  refine ⟨max R (8*r₀),Rp.trans_le (le_max_left _ _),k,kp,?_⟩
  intro γ cγ ext C cp sp c ch r around enough e circle x xin xp band fixed ε ep
  obtain ⟨ρ,ρp,grow⟩:=patch ε ep
  refine ⟨ρ,ρp,?_⟩
  intro N
  apply original_marks_coalescing_on_one_exact_projected_fiber_with_uniform_through_mark_sections_have_pairwise_disjoint_material_disks D.l D.finer Z P x ρp _ N
  · intro η hp
    filter_upwards [points γ cγ (fun t=>⟨(ext t).1,(le_max_left _ _).trans_lt (ext t).2⟩) C cp sp c ch r around enough e circle x xin xp band fixed N η hp] with i ⟨u,prop,ord⟩
    refine ⟨fun j=>u j.val,?_,fun j=>prop j.val j.isLt.le⟩
    intro j l eq
    by_contra ne
    have vals:j.val≠l.val:=fun h=>ne (Fin.ext h)
    have same:=congrArg (H ∘ Z i) eq
    rcases lt_or_gt_of_ne vals with lt|lt <;> rcases ord with pos|neg
    · exact ((pos j j.isLt.le l l.isLt.le lt).ne same)
    · exact ((neg j j.isLt.le l l.isLt.le lt).ne same.symm)
    · exact ((pos l l.isLt.le j j.isLt.le lt).ne same.symm)
    · exact ((neg l l.isLt.le j j.isLt.le lt).ne same)
  · intro q hit exactp
    have hs:=grow (γ 0) (ext 0).1 ((le_max_right _ _).trans_lt (ext 0).2) x xp band q hit (exactp.mono fun _ h=>h.trans xp)
    rw [←xp] at hs
    exact hs
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_point_of_a_wide_secondary_slab_circle_return_is_an_infinite_sheet_point_over_a_fixed_disk_inside_every_arbitrarily_small_spatial_ball
