import TwoAxisHelicoid.PaperEveryActualRegularSlabWithNonconstantLeafHeightsHasAStableGenuineCoveringDiskOrAllOfItsLeavesAreRelativelyClosedGenuineEmbeddedConformalDisksWithNoConormalPeriods
import TwoAxisHelicoid.PaperARegularLeafBetweenTwoConsecutiveGenuineSecondarySingularLevelsStaysInThatSameSlabHasNonconstantHeightAndCanAccumulateAtNoSingularPointOtherThanTheTwoFacePunctures
import TwoAxisHelicoid.PaperEachBoundedNonflatLeafOfAnArbitraryOriginalBlowdownHasTheEntireClosedComplexHeightStripBetweenItsTwoGenuineSingularPlanes
import TwoAxisHelicoid.PaperEveryFiniteComplexHeightWindowReturnsToACompactPhysicalSetAvoidingAllPrescribedFacePolesOfAnyEmbeddedMinimalDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff ENNReal
/-- At two actual singular heights an entire open regular gap has either
an actual stable covering disk, or each spatial leaf is an embedded disk
with vanishing periods; the same disk returns to bounded material in every
finite conjugate window at each face, away from every prescribed finite
set of points on that face. -/
theorem the_actual_material_in_every_open_gap_between_two_secondary_singular_heights_has_one_stable_genuine_conformal_cover_or_is_foliated_by_relatively_closed_fluxless_disks_with_full_complex_height_strip_and_compact_returns_on_both_faces
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
    let H:=fun v:E3=>inner ℝ n v
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀p∈S,∀q∈S,(∀z∈S,H z∉Ioo (H p) (H q)) →
    let V:={z:E3|H z∈Ioo (H p) (H q)}
    (∃y:E3,∃yr:y∈L\S,y∈V ∧ ∃D:SecondaryMaterialConformalCover A y yr,D.Stable) ∨
    ∀x:E3,∀reg:x∈L\S,x∈V → closure (A.leaf x)∩V=A.leaf x ∧
      ∃D:SecondaryMaterialConformalCover A x reg,¬D.Stable ∧
        (∃j:RiemannUnitDisk≃ₜA.leaf x,∀v,(j v:E3)=coordinateToEuclidean (D.F v)) ∧
        (∃N:E3→E3,ContinuousOn N (A.leaf x) ∧ (∀y∈A.leaf x,‖N y‖=1) ∧
          ∀(γ:ℝ→A.leaf x){u v:ℝ},u≤v → ContinuousOn γ (Icc u v) →
            ContDiff ℝ 1 ((fun a:A.leaf x=>surfaceCartesianEquiv (a:E3)) ∘ γ) → γ u=γ v →
            (∫t in u..v,surfaceCartesianEquiv (N (γ t)) ⨯₃ deriv ((fun a:A.leaf x=>surfaceCartesianEquiv (a:E3)) ∘ γ) t)=0) ∧
        let Z:=coordinateToEuclidean ∘ D.F
        ∃J:ℂ→ℂ,AnalyticOnNhd ℂ J complexUnitDisk ∧ (∀z∈complexUnitDisk,(J z).re=H (Z z)) ∧
          closure (J '' complexUnitDisk)=Complex.re ⁻¹' Icc (H p) (H q) ∧
          ∀u v:ℝ,u=H p ∨ u=H q → ∀P:Finset E3,P.Nonempty → (∀z∈P,H z=u) → ∀d>0,
            ∃K:Set E3,IsCompact K ∧ Disjoint K (P:Set E3) ∧
              ∀η>0,∃z∈complexUnitDisk,|(J z).re-u|<η ∧ |(J z).im-v|<d ∧ Z z∈K := by
  intro o b S L A H here hot p ps q qs gap V
  have bounded:=fun z zs=>(a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s c D.marks.positive tp D.l z).mpr zs
  have info:=every_true_secondary_leaf_through_an_open_gap_between_actual_singular_heights_has_nonconstant_height_and_only_the_two_face_punctures_as_possible_singular_accumulations D nz wh flat normal c tp tz here hot p ps q qs gap
  have qual(y:E3)(yl:y∈L)(yv:y∈V):A.leaf y⊆V ∧ ¬∃d:ℝ,∀z∈A.leaf y,inner ℝ n z=d:=by
    obtain ⟨_,inside,nonconstant,_⟩:=info y yl yv
    exact ⟨fun z hz=>inside z hz,nonconstant⟩
  have split:=A.every_regular_slab_of_nonconstant_height_leaves_has_an_actual_stable_disk_cover_or_all_leaves_are_genuine_relatively_closed_conformal_disks_with_zero_conormal_periods D.finer normal D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here n flat.1 (H p) (H q) bounded (fun y yv ys=>gap y ys yv) qual
  rcases split with stable|all
  · exact Or.inl stable
  right
  intro x reg xv
  obtain ⟨cl,D,single,⟨j,ag⟩,flux⟩:=all x reg xv
  refine ⟨cl,D,single,⟨j,ag⟩,flux,?_⟩
  let Z:=coordinateToEuclidean ∘ D.F
  have inside(y:E3)(yl:y∈A.leaf x):inner ℝ y n∈Ioo (H p) (H q):=by rw [real_inner_comm];exact (qual x reg.1 xv).1 yl
  have rel(y:E3)(yc:y∈closure (A.leaf x))(yi:inner ℝ y n∈Ioo (H p) (H q)):y∈A.leaf x:=by
    rw [real_inner_comm] at yi
    exact cl ▸ (show y∈closure (A.leaf x)∩V from ⟨yc,yi⟩)
  obtain ⟨J,an,hgt,full⟩:=a_relatively_closed_physical_harmonic_conformal_disk_in_any_finite_slab_has_the_entire_closed_complex_height_strip j ag D.physical flat.1 inside rel
  refine ⟨J,an,fun z iz=>(hgt z iz).trans (real_inner_comm _ _),full,?_⟩
  intro u v face P ne onFace d dp
  exact each_complex_height_window_of_a_relatively_proper_minimal_disk_in_any_finite_slab_revisits_a_compact_set_avoiding_arbitrarily_many_face_poles j ag (fun z hz=>⟨(D.physical z hz).1,(D.physical z hz).2.1⟩) flat.1 inside rel an hgt full u v face P ne (fun z zp=>(real_inner_comm _ _).trans (onFace z zp)) dp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_material_in_every_open_gap_between_two_secondary_singular_heights_has_one_stable_genuine_conformal_cover_or_is_foliated_by_relatively_closed_fluxless_disks_with_full_complex_height_strip_and_compact_returns_on_both_faces
