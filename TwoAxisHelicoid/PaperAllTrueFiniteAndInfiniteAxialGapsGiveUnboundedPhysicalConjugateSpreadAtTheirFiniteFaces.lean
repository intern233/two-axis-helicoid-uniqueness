import TwoAxisHelicoid.PaperARealLinearAxialCompanionBoundForcesTheEntireRawFoliation
import TwoAxisHelicoid.PaperTrueCentralPlanesParametrizeEveryAxialGapAsTheRealDiameterOfItsConformalDisk

noncomputable section
namespace TwoAxisHelicoid.Paper.TrueCentralAxis

open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi):
    ∃h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi),
      ∀u:ℂ→ℝ,(∀z∈complexUnitDisk,HarmonicAt u z) →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤ inner ℝ (h.W (h.forward z)) m-lo ∧ u z≤hi-inner ℝ (h.W (h.forward z)) m) →
      ∀z∈complexUnitDisk,u z=0:=by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨h⟩:=raw_real_axis_gap_is_an_exact_schwarz_diameter s horizontal vertical finer shrinks A blowup regular hits outside
    hs normal hS axis fp conf gap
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

open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate NNReal

theorem raw_finite_axial_leaf_has_every_height_conjugate_pair_in_its_closed_image    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi):
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi)) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi:=by
  obtain ⟨h,disj⟩:=raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS axis fp conf gap finite
  obtain ⟨H,an,data,h0,_,_⟩:=h.exists_real_symmetric_holomorphic_height axis fp.1
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have image:=raw_actual_axial_leaf_physical_height_image_is_exact_gap s horizontal vertical finer shrinks A blowup regular hits outside
    nc unit orth axis fp conf gap
  rw [finite] at image
  let v:=fun z=>(H z).re
  have range(z:ℂ)(hz:z∈complexUnitDisk):v z∈Ioo lo hi:=by
    rw [←image]
    have pos:h.W (h.forward z)∈A.leaf (t • m):=(h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
    exact ⟨_,pos,(data z hz).1.symm⟩
  have dj(u:ℂ→ℝ)(hu:HarmonicOnNhd u complexUnitDisk)(bd:∀z∈complexUnitDisk,0≤u z ∧ u z≤v z-lo ∧ u z≤hi-v z):
      ∀z∈complexUnitDisk,u z=0:=disj u hu (fun z hz=>by simpa only [v,(data z hz).1] using bd z hz)
  exact ⟨h,H,an,data,h0,disjoint_slab_boundaries_force_full_closed_complex_height_strip an range dj⟩

open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate

theorem raw_finite_axial_disk_has_simultaneous_true_strip_properness_and_closed_complex_image    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi):
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi)) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi ∧
      (∀z∈complexUnitDisk,(H z).re∈Ioo lo hi) ∧
      ∀b c:ℝ,lo<b→c<hi→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→(H z).re∈Icc b c→R<‖h.W (h.forward z)‖:=by
  obtain ⟨h,H,an,data,h0,cl⟩:=raw_finite_axial_leaf_has_every_height_conjugate_pair_in_its_closed_image s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS axis fp conf gap finite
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

open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate

theorem raw_bounded_axial_disk_has_dense_finite_joint_contacts_at_regular_points_of_both_faces    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi):
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi)) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ ∀c:ℝ,c=lo ∨ c=hi → ∀v:ℝ,∀d>0,
      ∃v':ℝ,|v'-v|<d ∧ ∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧ q∉S ∧
        (q,(⟨c,v'⟩:ℂ))∈closure ((fun z=>(h.W (h.forward z),H z)) '' complexUnitDisk):=by
  obtain ⟨h,H,an,data,h0,cl,range,esc⟩:=raw_finite_axial_disk_has_simultaneous_true_strip_properness_and_closed_complex_image s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS axis fp conf gap finite
  refine ⟨h,H,an,data,h0,?_⟩
  intro c face v d dp
  have realPart:=fun z hz=>(data z hz).1
  have ret:=fun (v:ℝ) (d:ℝ) (hd:0<d)=>h.each_finite_conjugate_window_revisits_a_compact_physical_annulus axis fp.1 an realPart range cl esc c v face hd
  obtain ⟨u,ud,q,ne,level,clu⟩:=compact_annular_windows_force_dense_joint_regular_plane_contacts realPart ret v d dp
  refine ⟨u,ud,q,ne,level,?_,clu⟩
  intro sing
  exact ne ((conf q sing).1.trans (congrArg (fun x:ℝ=>x • m) level))

open Set Function Filter Topology Metric Complex Matrix InnerProductSpace 
open scoped Topology ContDiff RealInnerProductSpace Manifold

theorem raw_bounded_gap_forces_dense_original_axial_companion_samples_at_regular_faces    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) :
    ∀c:ℝ,c=lo ∨ c=hi → ∀v:ℝ,∀d>0,∃u:ℝ,|u-v|<d ∧ ∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧ q∉S ∧
    ∀b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 (t • m))→
      ∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q) ∧
        Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) m)
          (l:Filter ℕ) (𝓝 u):=by
  obtain ⟨h,H,an,dat,h0,faces⟩:=raw_bounded_axial_disk_has_dense_finite_joint_contacts_at_regular_points_of_both_faces s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS axis fp conf gap finite
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨xr,_,single,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  let D:=A.leaf (t • m)
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have same:D\{0}=D:=by
    ext y
    refine ⟨fun hy=>hy.1,fun hy=>⟨hy,?_⟩⟩
    rintro rfl
    exact (A.leaf_subset_regular xr hy).2 org
  have intermediate:=A.single_leaf_actual_conormal_and_all_prescribed_original_companion_traces finer regular hits outside xr _ nc un orth single shrinks K Y R ck rc ru ro companion
  change ∃G:PhysicalLeafConormalData (D\{0}),OriginalEndCompanionTrace s a l Y (D\{0}) G.primitive at intermediate
  have labs:∃G:PhysicalLeafConormalData D,OriginalEndCompanionTrace s a l Y D G.primitive:=by
    rw [←same]
    exact intermediate
  obtain ⟨G',tr⟩:=labs
  have hit(y:E3)(yd:y∈D):∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 y):=by
    obtain ⟨p,cv⟩:=local_set_hits_have_full_converging_selection _ (hits y (A.leaf_subset_regular xr yd).1)
    exact ⟨p,cv.mono_left finer⟩
  obtain ⟨σ,sgn,applyTrace⟩:=h.every_finite_joint_disk_contact_lifts_to_the_original_end finer Y G' tr hit an (fun z hz=>(dat z hz).1) h0
  intro c face v d dp
  obtain ⟨u,close,q,axisoff,lvl,off,cl⟩:=faces c face (σ*v) d dp
  refine ⟨σ*u,?_,q,axisoff,lvl,off,?_⟩
  · rcases sgn with e|e
    · simpa only [e,one_mul] using close
    · simp only [e,neg_one_mul] at close ⊢
      rw [←abs_neg]
      simpa only [neg_sub,sub_neg_eq_add,add_comm] using close
  · intro b cb
    obtain ⟨p,cv,pv⟩:=applyTrace _ _ cl b cb
    refine ⟨p,cv,?_⟩
    rcases sgn with e|e
    · simpa only [e,one_mul] using pv
    · simpa only [e,neg_one_mul,neg_neg] using pv.neg

open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace

theorem raw_finite_gap_forces_unbounded_unreferenced_pairwise_original_companion_differences    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) 
    (c:ℝ)(face:c=lo ∨ c=hi) (T:ℝ):
    ∃u:ℝ,T<u ∧ ∃qPlus qMinus:E3,qPlus≠c • m ∧ qMinus≠c • m ∧ inner ℝ qPlus m=c ∧ inner ℝ qMinus m=c ∧ qPlus∉S ∧ qMinus∉S ∧
    ∃pPlus pMinus:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (pPlus j))) (l:Filter ℕ) (𝓝 qPlus) ∧
      Tendsto (fun j=>a j • coordinateToEuclidean (s.position (pMinus j))) (l:Filter ℕ) (𝓝 qMinus) ∧
      Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (pPlus j))-a j • coordinateToEuclidean (Y (pMinus j))) m)
        (l:Filter ℕ) (𝓝 u):=by
  have windows:=raw_bounded_gap_forces_dense_original_axial_companion_samples_at_regular_faces s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS axis fp conf gap finite K Y R ck rc ru ro companion c face
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have xr:=(raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap).1.1
  obtain ⟨b,bb⟩:=local_set_hits_have_full_converging_selection _ (hits (t • m) xr)
  obtain ⟨u,ue,qPlus,ua,ul,us,useq⟩:=windows (T+2) 1 (by norm_num)
  obtain ⟨v,ve,qMinus,va,vl,vs,vseq⟩:=windows 0 1 (by norm_num)
  obtain ⟨pPlus,cxPlus,cyPlus⟩:=useq b (bb.mono_left finer)
  obtain ⟨pMinus,cxMinus,cyMinus⟩:=vseq b (bb.mono_left finer)
  refine ⟨u-v,by linarith [(abs_lt.mp ue).1,(abs_lt.mp ve).2],qPlus,qMinus,ua,va,ul,vl,us,vs,pPlus,pMinus,cxPlus,cxMinus,?_⟩
  simpa only [inner_sub_left,sub_sub_sub_cancel_right] using cyPlus.sub cyMinus

open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ComplexConjugate

theorem raw_one_sided_axial_gap_forces_dense_joint_regular_face_contacts    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t c τ:ℝ}(gap:t • m∉S)(sgn:τ=1 ∨ τ= -1)
    (halfline:connectedComponentIn {q:ℝ|q • m∉S} t={q:ℝ|0<τ*(q-c)}):
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t {q:ℝ|0<τ*(q-c)}) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ ∀v:ℝ,∀d>0,∃u:ℝ,|u-v|<d ∧ ∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧ q∉S ∧
        (q,(⟨c,u⟩:ℂ))∈closure ((fun z=>(h.W (h.forward z),H z)) '' complexUnitDisk):=by
  have disk:=raw_real_axis_gap_is_an_exact_schwarz_diameter s horizontal vertical finer shrinks A blowup regular hits outside
    hs normal hS axis fp conf gap
  rw [halfline] at disk
  obtain ⟨h⟩:=disk
  obtain ⟨H,an,dat,h0,_,_⟩:=h.exists_real_symmetric_holomorphic_height axis fp.1
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let D:=A.leaf (t • m)
  obtain ⟨xr,_,_,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  have all:=raw_actual_axial_leaf_physical_height_image_is_exact_gap s horizontal vertical finer shrinks A blowup regular hits outside
    nc un orth axis fp conf gap
  rw [halfline] at all
  have above(z:ℂ)(hz:z∈complexUnitDisk):0<τ*((H z).re-c):=by
    rw [(dat z hz).1]
    change inner ℝ (h.W (h.forward z)) m∈{q:ℝ|0<τ*(q-c)}
    have zd:h.W (h.forward z)∈D:=(h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
    exact all.subset (mem_image_of_mem _ zd)
  have closedIn(y:E3)(cl:y∈closure D)(middle:0<τ*(inner ℝ y m-c)):y∈D:=by
    have off:inner ℝ y m • m∉S:=connectedComponentIn_subset _ _ (halfline.symm.subset (show inner ℝ y m∈{q:ℝ|0<τ*(q-c)} from middle))
    have yl:y∈L:=A.closedL.closure_subset_iff.mpr (fun z zd=>(A.leaf_subset_regular xr zd).1) cl
    obtain ⟨yr,single⟩:=(raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer shrinks A
      blowup regular hits outside nc un orth axis fp conf).1 y ⟨yl,off⟩
    exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr cl yr (fun mass=>
      single (A.concentration_regular_implies_double_sheets nc un orth finer regular hits ⟨yl,yr⟩ mass))
  refine ⟨h,H,an,dat,h0,?_⟩
  intro v d dp
  have ht:=fun z hz=>(dat z hz).1
  have returns:=fun (v:ℝ) (d:ℝ) (dp:0<d)=>h.each_halfplane_face_window_revisits_a_compact_regular_annulus axis fp.1 sgn an ht above closedIn v dp
  obtain ⟨u,near,q,off,level,cl⟩:=compact_annular_windows_force_dense_joint_regular_plane_contacts ht returns v d dp
  refine ⟨u,near,q,off,level,?_,cl⟩
  exact fun sing=>off ((conf q sing).1.trans (congrArg (fun x:ℝ=>x • m) level))

open Set Function Filter Topology Metric Complex Matrix InnerProductSpace 
open scoped Topology ContDiff RealInnerProductSpace Manifold

theorem raw_halfline_gap_forces_dense_original_axial_companion_samples_on_its_finite_face    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t c τ:ℝ}(gap:t • m∉S)(sgn:τ=1 ∨ τ= -1)
    (halfline:connectedComponentIn {q:ℝ|q • m∉S} t={q:ℝ|0<τ*(q-c)})
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) :
    ∀v:ℝ,∀d>0,∃u:ℝ,|u-v|<d ∧ ∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧ q∉S ∧
    ∀b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 (t • m))→
      ∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q) ∧
        Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) m)
          (l:Filter ℕ) (𝓝 u):=by
  obtain ⟨h,H,an,dat,h0,faces⟩:=raw_one_sided_axial_gap_forces_dense_joint_regular_face_contacts s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS axis fp conf gap sgn halfline
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨xr,_,single,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  let D:=A.leaf (t • m)
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have same:D\{0}=D:=by
    ext y
    refine ⟨fun hy=>hy.1,fun hy=>⟨hy,?_⟩⟩
    rintro rfl
    exact (A.leaf_subset_regular xr hy).2 org
  have intermediate:=A.single_leaf_actual_conormal_and_all_prescribed_original_companion_traces finer regular hits outside xr _ nc un orth single shrinks K Y R ck rc ru ro companion
  change ∃G:PhysicalLeafConormalData (D\{0}),OriginalEndCompanionTrace s a l Y (D\{0}) G.primitive at intermediate
  have labs:∃G:PhysicalLeafConormalData D,OriginalEndCompanionTrace s a l Y D G.primitive:=by
    rw [←same]
    exact intermediate
  obtain ⟨G',tr⟩:=labs
  have hit(y:E3)(yd:y∈D):∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 y):=by
    obtain ⟨p,cv⟩:=local_set_hits_have_full_converging_selection _ (hits y (A.leaf_subset_regular xr yd).1)
    exact ⟨p,cv.mono_left finer⟩
  obtain ⟨σ,sgn,applyTrace⟩:=h.every_finite_joint_disk_contact_lifts_to_the_original_end finer Y G' tr hit an (fun z hz=>(dat z hz).1) h0
  intro v d dp
  obtain ⟨u,close,q,axisoff,lvl,off,cl⟩:=faces (σ*v) d dp
  refine ⟨σ*u,?_,q,axisoff,lvl,off,?_⟩
  · rcases sgn with e|e
    · simpa only [e,one_mul] using close
    · simp only [e,neg_one_mul] at close ⊢
      rw [←abs_neg]
      simpa only [neg_sub,sub_neg_eq_add,add_comm] using close
  · intro b cb
    obtain ⟨p,cv,pv⟩:=applyTrace _ _ cl b cb
    refine ⟨p,cv,?_⟩
    rcases sgn with e|e
    · simpa only [e,one_mul] using pv
    · simpa only [e,neg_one_mul,neg_neg] using pv.neg

open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace

theorem raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t c τ:ℝ}(gap:t • m∉S)(sgn:τ=1 ∨ τ= -1)
    (halfline:connectedComponentIn {q:ℝ|q • m∉S} t={q:ℝ|0<τ*(q-c)})
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) 
    (T:ℝ):
    ∃u:ℝ,T<u ∧ ∃qPlus qMinus:E3,qPlus≠c • m ∧ qMinus≠c • m ∧ inner ℝ qPlus m=c ∧ inner ℝ qMinus m=c ∧ qPlus∉S ∧ qMinus∉S ∧
    ∃pPlus pMinus:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (pPlus j))) (l:Filter ℕ) (𝓝 qPlus) ∧
      Tendsto (fun j=>a j • coordinateToEuclidean (s.position (pMinus j))) (l:Filter ℕ) (𝓝 qMinus) ∧
      Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (pPlus j))-a j • coordinateToEuclidean (Y (pMinus j))) m)
        (l:Filter ℕ) (𝓝 u):=by
  have windows:=raw_halfline_gap_forces_dense_original_axial_companion_samples_on_its_finite_face s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS axis fp conf gap sgn halfline K Y R ck rc ru ro companion
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have xr:=(raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap).1.1
  obtain ⟨b,bb⟩:=local_set_hits_have_full_converging_selection _ (hits (t • m) xr)
  obtain ⟨u,ue,qPlus,ua,ul,us,useq⟩:=windows (T+2) 1 (by norm_num)
  obtain ⟨v,ve,qMinus,va,vl,vs,vseq⟩:=windows 0 1 (by norm_num)
  obtain ⟨pPlus,cxPlus,cyPlus⟩:=useq b (bb.mono_left finer)
  obtain ⟨pMinus,cxMinus,cyMinus⟩:=vseq b (bb.mono_left finer)
  refine ⟨u-v,by linarith [(abs_lt.mp ue).1,(abs_lt.mp ve).2],qPlus,qMinus,ua,va,ul,vl,us,vs,pPlus,pMinus,cxPlus,cxMinus,?_⟩
  simpa only [inner_sub_left,sub_sub_sub_cancel_right] using cyPlus.sub cyMinus

end TwoAxisHelicoid.Paper.TrueCentralAxis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_finite_axial_leaf_has_every_height_conjugate_pair_in_its_closed_image
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_finite_axial_disk_has_simultaneous_true_strip_properness_and_closed_complex_image
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_bounded_axial_disk_has_dense_finite_joint_contacts_at_regular_points_of_both_faces
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_bounded_gap_forces_dense_original_axial_companion_samples_at_regular_faces
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_finite_gap_forces_unbounded_unreferenced_pairwise_original_companion_differences
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_one_sided_axial_gap_forces_dense_joint_regular_face_contacts
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_halfline_gap_forces_dense_original_axial_companion_samples_on_its_finite_face
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face
