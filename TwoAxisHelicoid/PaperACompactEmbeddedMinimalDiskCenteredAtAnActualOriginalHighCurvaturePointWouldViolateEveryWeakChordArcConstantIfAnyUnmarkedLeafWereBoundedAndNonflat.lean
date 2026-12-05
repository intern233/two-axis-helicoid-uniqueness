import TwoAxisHelicoid.PaperEveryBoundedNonflatUnmarkedBlowdownLeafForcesArbitrarilyManyDisjointFixedRadiusIntrinsicCoreNeighborhoodsInsideOneShrinkingTransverseDisk
import TwoAxisHelicoid.TwoAxisSingularDiskPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- This is the literal weak chord-arc counterconfiguration for compact embedded minimal disks bounded by spheres centered on the disk. Both material witnesses have arbitrarily high curvature, lie almost at the same physical point, and even fail to connect within half the cutting radius on the entire surface. -/
theorem a_bounded_nonflat_unmarked_blowdown_leaf_would_violate_every_weak_chord_arc_constant_on_genuine_sphere_bounded_minimal_disks_centered_at_actual_high_curvature_points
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
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃x∈S,inner ℝ x n≠0 ∧ x≠0 ∧ IsFlatBlowdownPlane A n (inner ℝ x n) ∧
    ∀ρ>0,128*ρ≤‖x‖ → ∀δ>0,∀e>0,∀H:ℝ,∀ᶠ i in (l:Filter ℕ),∃p q:s.carrier,∃r∈Ioo (4*ρ) (5*ρ),
      TransverseDiskCutAt (fun w=>a i • s.position w) (X i p) r ∧ X i p∈ball x e ∧ X i q∈ball x e ∧
      H<κ i p ∧ H<κ i q ∧ q∈connectedComponentIn ((X i) ⁻¹' ball (X i p) (δ*r)) p ∧
      ¬HasShortPhysicalPath (X i) p q (r/2):=by
  intro X κ
  obtain ⟨x,xs,hh,nz,flat,_,_,all⟩:=one_arbitrarily_small_original_transverse_disk_on_a_bounded_nonflat_leaf_contains_arbitrarily_many_pairwise_disjoint_fixed_radius_intrinsic_neighborhoods_of_macroscopic_spiral_cores s finer sh A blow regular hits outside central yr gap bound
  obtain ⟨σ,L₀,C,_,_,_,_,supply⟩:=all (m:=24) (by norm_num) 1 zero_lt_one
  obtain ⟨B,_,cut⟩:=paper_dilated_transverse_ball_disks s
  refine ⟨x,xs,hh,nz,flat,?_⟩
  intro ρ rp room δ dp e ep H
  let b:=min ρ (δ*ρ)
  have bp:0<b:=lt_min rp (mul_pos dp rp)
  have br:b≤ρ:=min_le_left _ _
  have bd:b≤δ*ρ:=min_le_right _ _
  obtain ⟨h,hp,merged⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s A.positive sh nz (blow x xs) b bp
  let d:=min e (min h b)
  have ds:0<d:=lt_min ep (lt_min hp bp)
  have de:d≤e:=min_le_left _ _
  have dh:d≤h:=(min_le_right _ _).trans (min_le_left _ _)
  have db:d≤b:=(min_le_right _ _).trans (min_le_right _ _)
  have shrB:∀ᶠ i in atTop,a i*B<ρ:=(show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using sh.mul_const B).eventually_lt_const rp
  filter_upwards [supply (64*ρ) (by positivity) (by linarith only [room]) d ds H 2,merged.filter_mono finer,shrB.filter_mono finer] with i data join tiny
  obtain ⟨_,_,_,_,v,pack,_,disj⟩:=data
  let p:=v (0:Fin 2)
  let q:=v (1:Fin 2)
  have pp:=pack (0:Fin 2)
  have qp:=pack (1:Fin 2)
  have near:dist (X i p) x<d:=mem_ball.mp pp.2.1
  have tri:=dist_triangle x (X i p) 0
  rw [dist_zero_right,dist_zero_right,dist_comm x] at tri
  have required:a i*B+5*ρ≤‖X i p‖:=by linarith only [tiny,room,tri,near,db,br,rp]
  obtain ⟨r,rr,transverse⟩:=cut (a i) (A.positive i) ρ rp (X i p) required
  have eq:coordinateToEuclidean ∘ (fun w:s.carrier=>a i • s.position w)=X i:=funext (fun w=>map_smul _ _ _)
  have ct:TransverseDiskCutAt (fun w=>a i • s.position w) (X i p) r:=by
    unfold TransverseDiskCutAt
    rw [eq]
    exact transverse
  obtain ⟨γ,stay⟩:=join p q (ball_subset_ball dh pp.2.1) (ball_subset_ball dh qp.2.1)
  have whole:range γ⊆(X i) ⁻¹' ball (X i p) (δ*r):=by
    rintro _ ⟨j,rfl⟩
    have w:dist (X i (γ j)) x<b:=mem_ball.mp (stay j)
    have rad:=mul_lt_mul_of_pos_left rr.1 dp
    exact mem_ball.mpr (by nlinarith only [dist_triangle_right (X i (γ j)) (X i p) x,w,near,db,bd,rad,mul_pos dp rp])
  have together:=(isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range whole γ.target_mem_range
  refine ⟨p,q,r,rr,ct,ball_subset_ball de pp.2.1,ball_subset_ball de qp.2.1,pp.2.2.1,qp.2.2.1,together,?_⟩
  intro small
  have path:HasShortPhysicalPath (X i) p q ((64*ρ)/16):=small.mono (by linarith only [rr.2,rp])
  have self:HasShortPhysicalPath (X i) q q ((64*ρ)/16):=⟨Path.refl q,0,by positivity,by simpa only [Path.refl_apply,Function.comp_def] using LipschitzWith.const (X i q)⟩
  exact disjoint_left.mp (disj (show (0:Fin 2)≠1 by decide)) path self
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_nonflat_unmarked_blowdown_leaf_would_violate_every_weak_chord_arc_constant_on_genuine_sphere_bounded_minimal_disks_centered_at_actual_high_curvature_points
