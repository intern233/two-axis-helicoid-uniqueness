import TwoAxisHelicoid.PaperHarmonicMinorantsOnEmbeddedAxialSlabDisks
import TwoAxisHelicoid.PaperTrueAxialReflectedDiskHasOneRealHolomorphicHeight
import TwoAxisHelicoid.PaperBothBoundariesOfFiniteRegularSlabsAreFullPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- In a finite component of the complement of the actual axial singular
heights, the physical height in its reflected conformal disk has no
nontrivial harmonic minorant common to its distances from both faces. -/
theorem raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data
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
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi):
    ∃h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi),
      ∀u:ℂ→ℝ,(∀z∈complexUnitDisk,HarmonicAt u z) →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤ inner ℝ (h.W (h.forward z)) m-lo ∧ u z≤hi-inner ℝ (h.W (h.forward z)) m) →
      ∀z∈complexUnitDisk,u z=0:=by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨h⟩:=raw_real_axis_gap_is_an_exact_schwarz_diameter s horizontal vertical finer shrinks A blowup regular hits outside
    hs normal hS no axis fp conf gap
  rw [finite] at h
  refine ⟨h,?_⟩
  let D:=A.leaf (t • m)
  have hh(q:ℝ):inner ℝ (q • m) m=q:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
  obtain ⟨xr,_,_,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  have avoid:=raw_leaf_at_a_gap_height_cannot_reach_any_singular_height s horizontal vertical finer shrinks A blowup regular hits outside
    nc un orth axis fp conf xr.1 (by simpa only [hh] using gap)
  let height:=fun y:E3=>inner ℝ y m
  have pre:IsPreconnected (height '' D):=(A.leaf_isConnected _).isPreconnected.image _ (continuous_id.inner continuous_const).continuousOn
  have sub:height '' D⊆{c:ℝ|c • m∉S}:=fun _ ⟨y,hy,eq⟩=>eq ▸ (avoid y hy).1
  have base:t∈height '' D:=⟨_,A.mem_leaf_self _,hh t⟩
  have slab(y:E3)(yd:y∈D):height y∈Ioo lo hi:=by
    rw [←finite];exact pre.subset_connectedComponentIn base sub (mem_image_of_mem height yd)
  have closedIn(y:E3)(cl:y∈closure D)(middle:height y∈Ioo lo hi):y∈D:=by
    have off:height y • m∉S:=connectedComponentIn_subset _ _ (finite ▸ middle)
    have yl:y∈L:=A.closedL.closure_subset_iff.mpr (fun z zd=>(A.leaf_subset_regular xr zd).1) cl
    obtain ⟨yr,single⟩:=(raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer shrinks A
      blowup regular hits outside nc un orth axis fp conf).1 y ⟨yl,off⟩
    exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr cl yr (fun mass=>
      single (A.concentration_regular_implies_double_sheets nc un orth finer regular hits ⟨yl,yr⟩ mass))
  intro u pu minor
  obtain ⟨V,va,vr⟩:=InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (show HarmonicOnNhd u complexUnitDisk from pu)
  let v:=fun z=>u (h.backward z)
  have hv(z:ℂ)(hz:z∈complexUnitDisk):HarmonicAt v z:=by
    have hol:AnalyticAt ℂ (V ∘ h.backward) z:=(va _ (h.backward_maps hz)).comp (f:=h.backward) (h.backward_analytic _ hz)
    have agree:v=ᶠ[𝓝 z] fun w=>(V (h.backward w)).re:=Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw=>(vr (h.backward_maps hw)).symm)
    exact (harmonicAt_congr_nhds agree).mpr hol.harmonicAt_re
  have all:=actual_closed_subslab_disk_has_no_common_harmonic_height_minorant h.disk h.chart_agrees h.geometry axis slab closedIn hv
    (fun z hz=>by have claim:=minor _ (h.backward_maps hz);rw [(h.inverse_on z hz).2] at claim;exact claim)
  intro z hz
  have eq:=all _ (h.forward_maps hz)
  simpa only [v,(h.inverse_on z hz).1] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data
