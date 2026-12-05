import TwoAxisHelicoid.PaperOnlyTheCentralPlaneSpreadRemainsToForceTheFullRawSingularAxis
import TwoAxisHelicoid.PaperLinearOriginalAxialCompanionGrowthAnnihilatesEveryCentralPlaneSample
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A linear growth bound for the true original axial companion alone
forces full singular axis and full planar support for every coupled
raw atlas, including all its off-axis regular points. -/
theorem linear_original_axial_companion_growth_forces_full_flat_raw_support
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {B:ℝ}(growth:∀p:s.carrier,|inner ℝ m (coordinateToEuclidean (Y p))|≤B*(1+‖coordinateToEuclidean (s.position p)‖)):
    S=range (fun t:ℝ=>t • m) ∧ L=univ ∧
    ∀x:E3,x≠inner ℝ x m • m→x∈L\S ∧ IsFlatBlowdownPlane A m (inner ℝ x m):=by
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have unique(y:E3)(hy:y∈S)(zero:inner ℝ y m=0):y=0:=by simpa only [zero,zero_smul] using (conf y hy).1
  have central:=@linear_original_axial_companion_growth_annihilates_every_central_plane_sample s a l finer (shrinks.mono_left finer) S L A
    regular hits outside K ck Y R ru ro companion m fp org unique B growth
  have bd:OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m 0:=by
    refine ⟨0,?_⟩
    intro q z _ _ qh zh _ _ p w cp cw u lim
    have cv:= (central qh p cp).sub (central zh w cw)
    have at0:Tendsto (fun i=>inner ℝ (a i • coordinateToEuclidean (Y (p i))-a i • coordinateToEuclidean (Y (w i))) m) (l:Filter ℕ) (𝓝 0):=by
      simpa only [real_inner_comm m,inner_sub_right,sub_zero] using cv
    exact (tendsto_nhds_unique lim at0).le
  have full:=bounded_central_plane_companion_spread_alone_forces_the_entire_singular_axis s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf K Y R ck rc ru ro companion bd
  have flat(t:ℝ):IsFlatBlowdownPlane A m t:=by
    have mark:t • m∈S:=full ▸ mem_range_self t
    have eq:inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
    simpa only [eq] using (conf _ mark).2
  refine ⟨full,eq_univ_of_forall fun y=>(flat (inner ℝ y m)).2.1 rfl,?_⟩
  intro x off
  exact ⟨⟨(flat _).2.1 rfl,fun bad=>off (conf x bad).1⟩,flat _⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.linear_original_axial_companion_growth_forces_full_flat_raw_support
