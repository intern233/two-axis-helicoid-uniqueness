import TwoAxisHelicoid.PaperPointDependentEquatorialNormalEvents
import TwoAxisHelicoid.PaperSecondaryFullEquatorialConcentration
import TwoAxisHelicoid.PaperEquatorNormalsDetermineFlatAtlas
import TwoAxisHelicoid.PaperSingleFlatLeafPlaneExtension
import TwoAxisHelicoid.PaperParallelLeafClosure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Witnesses for the actual second blow-down of the original embedded surfaces. -/
structure ActualSecondaryConcentrationPlane (s:PaperSurface) (β:ℕ→ℝ) (n:E3) where
  P:Set E3
  L:Set E3
  l:Ultrafilter ℕ
  atlas:BlowdownRegularAtlas s β l P L
  finer:(l:Filter ℕ)≤atTop
  singular:∀x∈P,∀U∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,β i • coordinateToEuclidean (s.position q)∈U ∧
      C<surfaceCurvatureScale (fun t=>β i • s.position t) q
  regular:∀x∉P,∃U∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,β i • coordinateToEuclidean (s.position q)∈U→
      surfaceCurvatureScale (fun t=>β i • s.position t) q≤C
  hits:∀x∈L,∀U∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,β i • coordinateToEuclidean (s.position q)∈U
  outside:∀x∉L,∃U∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,β i • coordinateToEuclidean (s.position q)∉U
  flat:IsFlatBlowdownPlane atlas n 0
  equatorialSingular:P∩{x:E3|inner ℝ x n=0}={0}
  planeLeaf:∀x:E3,x≠0→inner ℝ x n=0→atlas.leaf x=({y:E3|inner ℝ y n=0}\{0}) ∧ atlas.HasUnboundedNormalFiber x

theorem extract_actual_secondary_concentration_plane (s:PaperSurface) {β:ℕ→ℝ} (bp:∀i,0<β i) (sh:Tendsto β atTop (𝓝 0))
    {n:E3} (unit:‖n‖=1) (geom:originalScalesRegularConcentrationPlane s β n)
    {N:s.carrier→E3} (nc:Continuous N) (normal:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (marks:originalScalesRecoverPlaneNormals s N β n):
    ∃φ:ℕ→ℕ,StrictMono φ ∧ Nonempty (ActualSecondaryConcentrationPlane s (β ∘ φ) n):=by
  obtain ⟨φ,P,L,l,inc,_,_,origin,_,fine,sing,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s β bp sh
  have g:=geom.subsequence inc
  have away(x:E3)(xn:x≠0)(h:inner ℝ x n=0):x∉P:=by
    intro inP
    obtain ⟨⟨δ,pos,C,bound⟩,_,_⟩:=g x xn h
    obtain ⟨j,bd,p,near,large⟩:=(bound.and (sing x inP (ball x δ) (ball_mem_nhds x pos) C)).exists
    exact large.not_ge (bd p near)
  let v:=concentrationPlaneInclusion unit 1
  have hv:inner ℝ v n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates unit) 1).property
  have vn:v≠0:=by intro e;have norm:‖v‖=‖(1:ℂ)‖:=(concentrationPlaneProjection_properties unit).2.2.2 1;rw [e,norm_zero,norm_one] at norm;norm_num at norm
  have flat:=A.flat_plane_of_original_normal_approximations fine reg hits outside N normal orth unit ⟨v,away v vn hv,hv⟩
    (fun x eq ρ ε rp ep=>fine (inc.tendsto_atTop.eventually (marks x eq ρ ε rp ep)))
  have cut:P∩{x:E3|inner ℝ x n=0}={0}:=by
    ext x
    refine ⟨fun hx=>by by_contra n0;exact away x n0 hx.2 hx.1,?_⟩
    rintro rfl
    exact ⟨origin,inner_zero_left _⟩
  refine ⟨φ,inc,⟨⟨P,L,l,A,fine,sing,reg,hits,outside,flat,cut,?_⟩⟩⟩
  intro x xn plane
  have regular:x∈L\P:=⟨flat.2.1 plane,away x xn plane⟩
  have count:(P ∩ {y:E3|inner ℝ y n=inner ℝ x n}).Countable:=by rw [plane,cut];exact countable_singleton _
  have full:=raw_single_flat_leaf_fills_plane_of_preconnected fine A reg hits outside regular unit
     (flat.2.2.2 x regular plane) (isPathConnected_plane_sdiff_of_countable_slice unit count).isConnected.isPreconnected
  have same:({y:E3|inner ℝ y n=0}\P)=({y:E3|inner ℝ y n=0}\{0}):=by
    ext u
    constructor
    · rintro ⟨eq,np⟩
      exact ⟨eq,fun h=>np ((show u=0 from h).symm ▸ origin)⟩
    · rintro ⟨eq,non⟩
      exact ⟨eq,away u non eq⟩
  refine ⟨by rwa [plane,same] at full,?_⟩
  apply (A.concentration_iff_unbounded_normal_fiber nc normal orth fine reg hits outside regular).mp
  intro U hu
  exact ((g x xn plane).2.1 U hu).mono_left fine
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.extract_actual_secondary_concentration_plane
