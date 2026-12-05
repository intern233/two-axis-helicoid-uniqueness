import TwoAxisHelicoid.PaperBothRealAxisGapEndpointsAreTrueSingularHeights
import TwoAxisHelicoid.PaperEntireClosedComplexStripAtEveryActualBoundedAxialGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate
/-- Each finite conjugate value can be approached at either actual face.
For these same physical samples any failure of the tangent planes to
flatten forces concentration at that one point on the true axis. -/
theorem every_finite_axial_face_conjugate_value_forces_flatness_or_concentration_at_its_axis_point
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
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧ H 0=(t:ℂ) ∧
      ∀c:ℝ,c=lo ∨ c=hi →∀v:ℝ,∃z:ℕ→ℂ,(∀i,z i∈complexUnitDisk) ∧
        Tendsto (H ∘ z) atTop (𝓝 (⟨c,v⟩:ℂ)) ∧
        let Y:=fun i=>h.W (h.forward (z i))
        ∃hy:∀i,Y i∈L\S,∀ε ρ:ℝ,0<ε→0<ρ→∀ᶠ i in atTop,
          let n:=euclideanUnitChartNormal (A.patches (Y i) (hy i)).position 0
          dist (Y i) (c • m)<ρ ∨ ‖n-m‖<ε ∨ ‖n+m‖<ε:=by
  obtain ⟨h,H,an,data,h0,cl⟩:=raw_finite_axial_leaf_has_every_height_conjugate_pair_in_its_closed_image s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS no axis fp conf gap finite
  obtain ⟨inc,left,right⟩:=both_endpoints_of_actual_finite_real_gap_are_excluded (G:={q:ℝ|q • m∉S}) gap finite
  have order:=inc.1.trans inc.2
  obtain ⟨_,_,_,levels⟩:=raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A blowup regular hits outside axis fp conf
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have center: t • m∈L\S:=(raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A blowup regular hits outside nc un orth axis fp conf gap).1
  refine ⟨h,H,an,data,h0,?_⟩
  intro c face v
  have inStrip:c∈Icc lo hi:=by rcases face with rfl|rfl;exact ⟨le_rfl,order.le⟩;exact ⟨order.le,le_rfl⟩
  have flat:IsFlatBlowdownPlane A m c:=(levels c).mp (by rcases face with rfl|rfl;exact not_not.mp left;exact not_not.mp right)
  have mem:(⟨c,v⟩:ℂ)∈closure (H '' complexUnitDisk):=cl ▸ inStrip
  obtain ⟨w,iw,C⟩:=mem_closure_iff_seq_limit.mp mem
  choose z iz eq using iw
  have equal:H ∘ z=w:=funext eq
  refine ⟨z,iz,equal ▸ C,?_⟩
  intro Y
  have yr(i:ℕ):Y i∈L\S:=by
    apply A.leaf_subset_regular center
    change h.W (h.forward (z i))∈A.leaf (t • m)
    exact (h.chart_agrees ⟨_,h.forward_maps (iz i)⟩) ▸ (h.disk ⟨_,h.forward_maps (iz i)⟩).property
  refine ⟨yr,?_⟩
  intro ε ρ ep rp
  have hs0:Tendsto (fun i=>inner ℝ (Y i) m) atTop (𝓝 c):=by
    have HH:Tendsto ((fun w:ℂ=>w.re) ∘ (H ∘ z)) atTop (𝓝 c):=Complex.continuous_re.continuousAt.tendsto.comp (equal ▸ C)
    exact HH.congr (fun i=>(data _ (iz i)).1)
  obtain ⟨η,epos,ctrl⟩:=two_axis_raw_flat_levels_have_uniform_normals_on_the_entire_punctured_plane s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS no flat (fun y hy=>(conf _ hy).1) ε ρ ep rp
  filter_upwards [Metric.tendsto_nhds.mp hs0 η epos] with i near
  by_cases close:dist (Y i) (c • m)<ρ
  · exact Or.inl close
  · exact Or.inr (ctrl (Y i) (yr i) (le_of_not_gt close) (by simpa only [Real.dist_eq] using near.le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_finite_axial_face_conjugate_value_forces_flatness_or_concentration_at_its_axis_point
