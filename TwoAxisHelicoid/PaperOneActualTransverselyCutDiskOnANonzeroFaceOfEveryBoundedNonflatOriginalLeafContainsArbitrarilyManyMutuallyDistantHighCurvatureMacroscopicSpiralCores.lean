import TwoAxisHelicoid.PaperOneArbitrarilySmallSpatialWindowAtACoincidentCompanionSingularityCarriesHighCurvatureMacroscopicSpiralCoresAtEveryPrescribedRelativeCompanionHeight
import TwoAxisHelicoid.PaperEveryBoundedNonflatLeafOfAnyUnmarkedOriginalBlowdownHasANonzeroGenuineFaceSingularityWhereTheEntireRealLineOfTrueMaterialCompanionDifferencesIsAttained
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- On one nonzero flat face of a bounded nonflat leaf, the very same true disk contains any desired number of macroscopically separated intrinsic centers of genuine high-curvature two-sheet graphs. All the centers and their shared companion anchor can be taken arbitrarily close to the same physical point. -/
theorem one_actual_transversely_cut_disk_on_a_nonzero_face_of_every_bounded_nonflat_original_leaf_carries_simultaneous_macroscopic_spiral_cores_with_arbitrarily_large_pairwise_intrinsic_separation
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃x∈S,inner ℝ x n≠0 ∧ x≠0 ∧ IsFlatBlowdownPlane A n (inner ℝ x n) ∧
    ∃ν:E3→E3,IsGeometricUnitNormalField s.image ν ∧ ∀{m:ℕ},24≤ m → ∀η>0,
    ∃σ L₀ C:ℝ,0<σ ∧ σ≤η ∧ 0<L₀ ∧ 1≤C ∧ ∀R>0,R≤‖x‖/2 → ∀d>0,∀H T:ℝ,∀ᶠ i in l,
      ∃r∈Ioo (R/2) R,∃q:s.carrier,
      let D:=connectedComponentIn ((X i) ⁻¹' ball x r) q
      TransverseDiskCutAt (fun w=>a i • s.position w) x r ∧
      ∃v:Icc (0:ℝ) T→s.carrier,(∀y:Icc (0:ℝ) T,v y∈D ∧ X i (v y)∈ball x d ∧ H<κ i (v y) ∧ 0<κ i (v y) ∧
        Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (v y) (C/κ i (v y)) L₀ m σ)) ∧
      ∀y z:Icc (0:ℝ) T,∀γ:Path (v y) (v z),∀k:ℝ≥0,LipschitzWith k (X i ∘ γ) → (∀j:unitInterval,γ j∈D) → |y.val-z.val|≤(k:ℝ)+2*d:=by
  intro X κ
  obtain ⟨x,xs,height,nz,flat,K,Y,_,kc,_,_,_,law,gaps⟩:=a_bounded_nonflat_leaf_of_any_original_blowdown_forces_every_real_coincident_point_companion_difference_at_one_nonzero_face_singularity s finer sh A blow regular hits outside central yr gap bound
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  refine ⟨x,xs,height,nz,flat,ν,normal,?_⟩
  intro m turns η ep
  obtain ⟨σ,L₀,C,U,sp,sη,lp,cp,_,family⟩:=one_tiny_spatial_window_contains_simultaneously_all_prescribed_companion_heights_to_arbitrary_accuracy_on_high_curvature_cores_of_genuine_macroscopic_opposite_spirals s central.1 normal kc (fun p u off dx=>⟨(law p u off dx).1,fun v=>((law p u off dx).2 v).2.le⟩) A.positive sh finer nz (blow x xs) gaps turns η ep
  obtain ⟨h,hp,_,raw⟩:=raw_singular_samples_in_one_original_disk
  refine ⟨σ,L₀,C,sp,sη,lp,cp,?_⟩
  intro R rp rx d dp H T
  let e:=min d (h*R)
  have epos:0<e:=lt_min dp (mul_pos hp rp)
  have ed:e≤d:=min_le_left _ _
  have eh:e≤h*R:=min_le_right _ _
  have avoid:(0:E3)∉closedBall x R:=by intro bad;have edge:=mem_closedBall.mp bad;rw [dist_zero_left] at edge;linarith only [edge,rx,rp]
  have guard:=raw_compact_region_away_origin_avoids_original_core sh (isCompact_closedBall x R) avoid kc
  filter_upwards [family e epos H T,(raw s A.positive sh x nz (blow x xs) R rp rx).filter_mono finer,guard.filter_mono finer] with i pack disk off
  let Q:=fun w:s.carrier=>a i • coordinateToEuclidean (Y w)
  obtain ⟨u,v,_,props⟩:=pack
  obtain ⟨r,rr,q,cut,_,cover⟩:=disk
  have point:coordinateToEuclidean ∘ (fun p:s.carrier=>a i • s.position p)=X i:=funext (fun p=>map_smul _ _ _)
  change ∀p:s.carrier,(coordinateToEuclidean ∘ (fun p:s.carrier=>a i • s.position p)) p∈ball x (h*R) → p∈connectedComponentIn ((coordinateToEuclidean ∘ (fun p:s.carrier=>a i • s.position p)) ⁻¹' ball x r) q at cover
  rw [point] at cover
  refine ⟨r,rr,q,cut,v,?_,?_⟩
  · intro y
    obtain ⟨near,high,kp,_,pair,_⟩:=props y
    exact ⟨cover _ (ball_subset_ball eh near),ball_subset_ball ed near,high,kp,pair⟩
  intro y z γ k lip stay
  have distQ:=the_actual_original_companion_chord_is_bounded_by_the_scaled_physical_speed_of_every_material_path_lying_outside_its_compact_core s K Y (fun p u out dx=>⟨(law p u out dx).1,fun v=>((law p u out dx).2 v).2.le⟩) (a i) γ lip (fun j=>off _ (ball_subset_closedBall (ball_subset_ball rr.2.le (show X i (γ j)∈ball x r from connectedComponentIn_subset ((X i) ⁻¹' ball x r) q (stay j)))))
  change dist (Q (v z)) (Q (v y))≤(k:ℝ) at distQ
  rw [dist_comm,dist_eq_norm] at distQ
  let hgt:=fun y:Icc (0:ℝ) T=>inner ℝ (Q (v y)-Q u) n
  have gy:|hgt y-y.val|≤d:=(props y).2.2.2.1.le.trans ed
  have gz:|hgt z-z.val|≤d:=(props z).2.2.2.1.le.trans ed
  have sub:hgt y-hgt z=inner ℝ (Q (v y)-Q (v z)) n:=by dsimp only [hgt];rw [←inner_sub_left];congr 1;abel
  have step:=abs_real_inner_le_norm (Q (v y)-Q (v z)) n
  rw [central.1,mul_one,←sub] at step
  have cv:=abs_le.mp (step.trans distQ)
  rw [abs_le] at gy gz ⊢
  constructor <;> linarith only [gy.1,gy.2,gz.1,gz.2,cv.1,cv.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_actual_transversely_cut_disk_on_a_nonzero_face_of_every_bounded_nonflat_original_leaf_carries_simultaneous_macroscopic_spiral_cores_with_arbitrarily_large_pairwise_intrinsic_separation
