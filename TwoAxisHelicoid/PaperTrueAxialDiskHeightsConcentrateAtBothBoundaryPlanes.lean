import TwoAxisHelicoid.PaperDisjointHarmonicSlabHeightsForceActualPoissonConcentration
import TwoAxisHelicoid.PaperFiniteAxialGapsHaveDisjointHarmonicBoundaryData
import TwoAxisHelicoid.PaperTrueAxialLeafHasTheExactPhysicalHeightInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem circle_means_of_distance_to_either_slab_face_tend_to_zero
    {h:ℂ→ℝ}{lo hi:ℝ}(ph:HarmonicOnNhd h complexUnitDisk)
    (range:∀z∈complexUnitDisk,h z∈Ioo lo hi)
    (disj:∀u:ℂ→ℝ,HarmonicOnNhd u complexUnitDisk →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤h z-lo ∧ u z≤hi-h z) →∀z∈complexUnitDisk,u z=0):
    Tendsto (fun r=>Real.circleAverage (fun z=>min (h z-lo) (hi-h z)) 0 r) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  classical
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l fine
  let r:=fun x:ℝ=>if x∈Ioo (0:ℝ) 1 then x else 1/2
  have good:∀x,r x∈Ioo (0:ℝ) 1:=by intro x;dsimp [r];split_ifs with g;exact g;norm_num
  have event:Ioo (0:ℝ) 1∈(l:Filter ℝ):=fine (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))) self_mem_nhdsWithin)
  have ev:r=ᶠ[(l:Filter ℝ)] id:=Filter.eventually_of_mem event (fun x hx=>ite_eq_left hx)
  have ll:Tendsto id (l:Filter ℝ) (𝓝 (1:ℝ)):=fine.trans nhdsWithin_le_nhds
  have C:Tendsto r (l:Filter ℝ) (𝓝 (1:ℝ)):=ll.congr' ev.symm
  have lim:=(two_harmonic_slab_faces_force_poisson_concentration ph range disj l good C).1
  apply lim.congr'
  filter_upwards [ev] with x ex
  rw [ex];rfl

/-- On each actual finite axial gap, the circle mean in the canonical
reflection disk of the distance to the nearer of the two boundary
planes converges to zero as the radius tends to one. -/
theorem raw_finite_axial_disk_circle_height_concentrates_at_the_two_physical_faces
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
      let v:=fun z=>inner ℝ (h.W (h.forward z)) m
      Tendsto (fun r=>Real.circleAverage (fun z=>min (v z-lo) (hi-v z)) 0 r) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  obtain ⟨h,disj⟩:=raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf gap finite
  refine ⟨h,?_⟩
  intro v
  obtain ⟨H,an,data,_,_,_⟩:=h.exists_real_symmetric_holomorphic_height axis fp.1
  have harmonic:HarmonicOnNhd v complexUnitDisk:=fun z hz=>(harmonicAt_congr_nhds
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw=>(data w hw).1.symm))).mpr (an z hz).harmonicAt_re
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have image:=raw_actual_axial_leaf_physical_height_image_is_exact_gap s horizontal vertical finer shrinks A blowup regular hits outside
    nc unit orth axis fp conf gap
  rw [finite] at image
  apply circle_means_of_distance_to_either_slab_face_tend_to_zero harmonic _ disj
  intro z hz
  have pos:h.W (h.forward z)∈A.leaf (t • m):=(h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
  rw [←image]
  exact mem_image_of_mem _ pos
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.circle_means_of_distance_to_either_slab_face_tend_to_zero
#print axioms TwoAxisHelicoid.Paper.raw_finite_axial_disk_circle_height_concentrates_at_the_two_physical_faces
