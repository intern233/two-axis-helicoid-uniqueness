import TwoAxisHelicoid.PaperFilledConormalPhysicalParameter
import TwoAxisHelicoid.PaperImmersedParameterTangentFactor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped ContDiff Topology

theorem BlowdownRegularAtlas.filled_exact_normal_perpendicular_in_all_charts
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) (R : PhysicalLeafConormalData (A.leaf x \ {0}))
    (G : RemovableLeafPoint (A.leaf x) S → E3 × RawSpatialCoordinates) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    (∀ p, Tendsto (fun q : RemovableLeafPoint (A.leaf x) S =>
       (R.normal q.position,R.primitive q.position)) (𝓝[≠] p) (𝓝 (G p))) →
    ∀ (P : RemovableLeafChart (A.leaf x) S) c, c ∈ P.domain → ∀ v : ℂ,
      inner ℝ (coordinateToEuclidean (fderiv ℝ P.X c v)) (G (P.point c)).1 = 0 := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro limits P c cd v
  let e := C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv ∈ C.atlas from ⟨P,rfl⟩)
  have cm : c ∈ e.target := cd
  have delete : Tendsto P.point (𝓝[≠] c) (𝓝[≠] (P.point c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(e.symm.continuousAt cm).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s:={c}ᶜ),nhdsWithin_le_nhds (P.isOpen_domain.mem_nhds cd)] with w ne wd
    exact fun same => ne (e.symm.injOn wd cm same)
  have vlim := continuous_fst.continuousAt.tendsto.comp ((limits (P.point c)).comp delete)
  let T := fun z => coordinateToEuclidean (fderiv ℝ P.X z v)
  have dcont : ContinuousAt T c :=
    coordinateToEuclidean.continuous.continuousAt.comp (((P.analyticAt cd).contDiffAt (n:=2)).continuousAt_fderiv
      (by norm_num) |>.clm_apply continuousAt_const)
  have limit : Tendsto (fun z => inner ℝ (T z) (R.normal (P.point z).position)) (𝓝[≠] c)
      (𝓝 (inner ℝ (T c) (G (P.point c)).1)) :=
    (dcont.tendsto.mono_left nhdsWithin_le_nhds).inner vlim
  have punct := P.punctured_off_spatial_origin cd
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp punct
  have zero : (fun z => inner ℝ (T z) (R.normal (P.point z).position)) =ᶠ[𝓝[≠] c] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin (s:={c}ᶜ),nhdsWithin_le_nhds (P.isOpen_domain.mem_nhds cd),
      nhdsWithin_le_nhds (ball_mem_nhds c rp)] with z ne zd zr
    have inside : ∀ᶠ w in 𝓝 z, coordinateToEuclidean (P.X w) ∈ A.leaf x \ {0} := by
      filter_upwards [isOpen_ball.mem_nhds zr,eventually_ne_nhds (show z ≠ c from ne)] with w wr nw using sub wr nw
    rw [P.point_position zd]
    exact R.orthogonal P.X z _ (P.analyticAt zd).differentiableAt.hasFDerivAt inside v
  exact tendsto_nhds_unique limit (tendsto_const_nhds.congr' zero.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_exact_normal_perpendicular_in_all_charts

