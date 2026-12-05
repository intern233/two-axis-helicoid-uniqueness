import TwoAxisHelicoid.PaperPropernessOfInteriorSubstripsAfterTheTrueReflectionNormalization
import TwoAxisHelicoid.PaperEntireClosedComplexStripAtEveryActualBoundedAxialGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate

/-- The full complex height and all physical compact interior substrip
exhaustions live on exactly the same reflected conformal disk. -/
theorem raw_finite_axial_disk_has_simultaneous_true_strip_properness_and_closed_complex_image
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
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi)) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi ∧
      (∀z∈complexUnitDisk,(H z).re∈Ioo lo hi) ∧
      ∀b c:ℝ,lo<b→c<hi→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→(H z).re∈Icc b c→R<‖h.W (h.forward z)‖:=by
  obtain ⟨h,H,an,data,h0,cl⟩:=raw_finite_axial_leaf_has_every_height_conjugate_pair_in_its_closed_image s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS no axis fp conf gap finite
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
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
  have esc:=h.closed_substrips_escape_in_the_reflected_parameter closedIn
  refine ⟨h,H,an,data,h0,cl,?_,?_⟩
  · intro z hz
    rw [(data z hz).1]
    apply slab
    exact (h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
  · intro b c lb ch R
    obtain ⟨r,r1,far⟩:=esc b c lb ch R
    exact ⟨r,r1,fun z hz rz inside=>far z hz rz ((data z hz).1 ▸ inside)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_axial_disk_has_simultaneous_true_strip_properness_and_closed_complex_image
