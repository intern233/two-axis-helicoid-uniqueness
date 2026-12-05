import TwoAxisHelicoid.PaperDisjointHarmonicSlabFacesForceUnboundedConjugate
import TwoAxisHelicoid.PaperTwoAtomAngularDistributionInActualFiniteSlabs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate NNReal

/-- On the very same marked disk, the analytic height has conjugate
unbounded on both sides and its angular height distribution converges
to the two explicit positive masses at the actual bounding planes. -/
theorem raw_finite_axial_disk_has_two_exact_face_masses_and_unbounded_conjugate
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
      H 0=(t:ℂ) ∧ (∀B:ℝ,∃z∈complexUnitDisk,(H z).im<B ∧ -B<(H (conj z)).im) ∧
      0<(hi-t)/(hi-lo) ∧ 0<(t-lo)/(hi-lo) ∧
      ∀ (f:ℝ→ℝ) {K:ℝ≥0},LipschitzWith K f →
        Tendsto (fun r=>Real.circleAverage (fun z=>f (H z).re) 0 r) (𝓝[<] (1:ℝ))
          (𝓝 (((hi-t)/(hi-lo))*f lo+((t-lo)/(hi-lo))*f hi)):=by
  obtain ⟨h,disj⟩:=raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf gap finite
  obtain ⟨H,an,data,h0,_,_⟩:=h.exists_real_symmetric_holomorphic_height axis fp.1
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have image:=raw_actual_axial_leaf_physical_height_image_is_exact_gap s horizontal vertical finer shrinks A blowup regular hits outside
    nc unit orth axis fp conf gap
  rw [finite] at image
  let v:=fun z=>(H z).re
  have ph:HarmonicOnNhd v complexUnitDisk:=fun z hz=>(an z hz).harmonicAt_re
  have range(z:ℂ)(hz:z∈complexUnitDisk):v z∈Ioo lo hi:=by
    rw [←image]
    have pos:h.W (h.forward z)∈A.leaf (t • m):=(h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
    exact ⟨_,pos,(data z hz).1.symm⟩
  have dj(u:ℂ→ℝ)(hu:HarmonicOnNhd u complexUnitDisk)(bd:∀z∈complexUnitDisk,0≤u z ∧ u z≤v z-lo ∧ u z≤hi-v z):
      ∀z∈complexUnitDisk,u z=0:=disj u hu (fun z hz=>by simpa only [v,(data z hz).1] using bd z hz)
  have zo:(0:ℂ)∈complexUnitDisk:=by simp
  have at0:v 0=t:=by simp [v,h0]
  have inGap:t∈Ioo lo hi:=at0 ▸ range 0 zo
  have den:0<hi-lo:=sub_pos.mpr (inGap.1.trans inGap.2)
  refine ⟨h,H,an,data,h0,?_,div_pos (sub_pos.mpr inGap.2) den,div_pos (sub_pos.mpr inGap.1) den,?_⟩
  · intro B
    obtain ⟨z,hz,bound⟩:=disjoint_height_faces_force_unbounded_negative_conjugate an range dj B
    exact ⟨z,hz,bound,by rw [(data z hz).2,conj_im];linarith⟩
  · intro f K lip
    have conc:=circle_means_of_distance_to_either_slab_face_tend_to_zero ph range dj
    simpa only [at0] using a_two_face_harmonic_disk_has_the_exact_two_atom_angular_distribution ph range conc lip
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_axial_disk_has_two_exact_face_masses_and_unbounded_conjugate
