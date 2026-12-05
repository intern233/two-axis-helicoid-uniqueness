import TwoAxisHelicoid.PaperASeparatedFamilyOfCentersInOneActualDiskHasPairwiseDisjointFixedSizeMaterialShortPathBallsContainedInTheSameDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- Fix any small cutting radius in advance. One actual transverse disk then contains arbitrarily many pairwise disjoint intrinsic neighborhoods of radius R/16, each centered at arbitrarily high curvature and arbitrarily close to the same physical point. Each center carries the selected macroscopic opposite graphs. -/
theorem one_arbitrarily_small_original_transverse_disk_on_a_bounded_nonflat_leaf_contains_arbitrarily_many_pairwise_disjoint_fixed_radius_intrinsic_neighborhoods_of_macroscopic_spiral_cores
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
    ∃σ L₀ C:ℝ,0<σ ∧ σ≤η ∧ 0<L₀ ∧ 1≤C ∧ ∀R>0,R≤‖x‖/2 → ∀d>0,∀H:ℝ,∀N:ℕ,∀ᶠ i in l,
      ∃r∈Ioo (R/2) R,∃q:s.carrier,
      let D:=connectedComponentIn ((X i) ⁻¹' ball x r) q
      TransverseDiskCutAt (fun w=>a i • s.position w) x r ∧ ∃v:Fin N→s.carrier,
      (∀j:Fin N,v j∈D ∧ X i (v j)∈ball x d ∧ H<κ i (v j) ∧ 0<κ i (v j) ∧
        Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (v j) (C/κ i (v j)) L₀ m σ)) ∧
      (∀j:Fin N,{w|HasShortPhysicalPath (X i) (v j) w (R/16)}⊆D) ∧
      Pairwise (fun j k:Fin N=>Disjoint {w|HasShortPhysicalPath (X i) (v j) w (R/16)} {w|HasShortPhysicalPath (X i) (v k) w (R/16)}):=by
  intro X κ
  obtain ⟨x,xs,ht,nz,flat,ν,normal,all⟩:=one_actual_transversely_cut_disk_on_a_nonzero_face_of_every_bounded_nonflat_original_leaf_carries_simultaneous_macroscopic_spiral_cores_with_arbitrarily_large_pairwise_intrinsic_separation s finer sh A blow regular hits outside central yr gap bound
  refine ⟨x,xs,ht,nz,flat,ν,normal,?_⟩
  intro m turns η ep
  obtain ⟨σ,L₀,C,sp,sη,lp,cp,reach⟩:=all turns η ep
  refine ⟨σ,L₀,C,sp,sη,lp,cp,?_⟩
  intro R rp rx d dp H N
  let e:=min d (R/20)
  have epos:0<e:=lt_min dp (by positivity)
  have ed:e≤d:=min_le_left _ _
  have er:e≤R/20:=min_le_right _ _
  let T:ℝ:=(N:ℝ)*(R+1)
  let y:=fun j:Fin N=>(⟨(j.val:ℝ)*(R+1),mul_nonneg (Nat.cast_nonneg _) (by positivity),mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) (by positivity)⟩:Icc (0:ℝ) T)
  have spacing (j k:Fin N)(ne:j≠k):R+1≤|(y j).val-(y k).val|:=by
    have neq:j.val≠k.val:=fun e=>ne (Fin.ext e)
    have lower:1≤|(j.val:ℝ)-(k.val:ℝ)|:=by
      rcases lt_or_gt_of_ne neq with jl|kl
      · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr jl.le))]
        have l: j.val+1≤k.val:=jl
        exact_mod_cast (show (1:ℝ)≤ -((j.val:ℝ)-(k.val:ℝ)) by linarith only [(show (j.val:ℝ)+1≤(k.val:ℝ) by exact_mod_cast l)])
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr kl.le))]
        have l:k.val+1≤j.val:=kl
        linarith only [(show (k.val:ℝ)+1≤(j.val:ℝ) by exact_mod_cast l)]
    change R+1≤|(j.val:ℝ)*(R+1)-(k.val:ℝ)*(R+1)|
    rw [←sub_mul,abs_mul,abs_of_pos (show 0<R+1 by linarith)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right lower (show 0≤R+1 by linarith)
  filter_upwards [reach R rp rx e epos H T] with i entry
  obtain ⟨r,rr,q,cut,v,props,sep⟩:=entry
  refine ⟨r,rr,q,cut,v ∘ y,fun j=>⟨(props _).1,ball_subset_ball ed (props _).2.1,(props _).2.2⟩,?_⟩
  apply quantitative_intrinsic_separation_in_one_transverse_spatial_disk_produces_pairwise_disjoint_positive_radius_actual_material_path_balls_in_that_disk (X i) x q r e (R/16) (v ∘ y) (fun j=>(props _).1) (fun j=>(mem_ball.mp (props _).2.1).le) (by linarith only [rr.1,er,rp])
  intro j k ne γ K lip stay
  have far:=sep (y j) (y k) γ K lip stay
  linarith only [far,spacing j k ne,er,rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_arbitrarily_small_original_transverse_disk_on_a_bounded_nonflat_leaf_contains_arbitrarily_many_pairwise_disjoint_fixed_radius_intrinsic_neighborhoods_of_macroscopic_spiral_cores
