import TwoAxisHelicoid.PaperAllActualOriginalMaterialSufficientlyNearAnyTrueCurvatureSingularityIncludingTheCollapsedTopologyCanBeJoinedInsideAnyPrescribedSpatialNeighborhoodOfThatPoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Connectivity of the genuine singular set propagates actual joinedness
between all proximal original material, in the prescribed corridor. The
region may pass through the collapsed topological core. -/
theorem RawEndLimit.all_original_samples_near_any_two_points_of_a_preconnected_part_of_the_curvature_singular_set_can_be_joined_inside_every_open_spatial_corridor_containing_it
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a) {K O:Set E3} (connected:IsPreconnected K) (ks:K⊆D.P)
    (op:IsOpen O) (ko:K⊆O) {x y:E3} (xk:x∈K) (yk:y∈K):
    let Y:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃r>0,∃t>0,∀ᶠ i in (D.l:Filter ℕ),∀p q:s.carrier,Y i p∈ball x r → Y i q∈ball y t →
      JoinedIn ((Y i) ⁻¹' O) p q := by
  classical
  intro Y
  let rel:=fun (z w:E3)=>∃r>0,∃t>0,∀ᶠ i in (D.l:Filter ℕ),∀p q:s.carrier,Y i p∈ball z r → Y i q∈ball w t →
    JoinedIn ((Y i) ⁻¹' O) p q
  have self (z:E3) (zk:z∈K) : rel z z := by
    obtain ⟨r,rp,inO⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds (ko zk))
    obtain ⟨t,tp,join⟩:=D.at_every_actual_curvature_singularity_including_the_collapsed_core_all_original_material_near_the_point_can_be_joined_in_any_prescribed_spatial_neighborhood (ks zk) r rp
    exact ⟨t,tp,t,tp,join.mono fun i get p q nearP nearQ=>(get p q nearP nearQ).mono (preimage_mono inO)⟩
  have symm {z w:E3} (zw:rel z w) : rel w z := by
    obtain ⟨r,rp,t,tp,get⟩:=zw
    exact ⟨t,tp,r,rp,get.mono fun i join p q nearP nearQ=>(join q p nearQ nearP).symm⟩
  have trans {z w v:E3} (wk:w∈K) (zw:rel z w) (wv:rel w v) : rel z v := by
    obtain ⟨r,rp,d,dp,first⟩:=zw
    obtain ⟨b,bp,t,tp,last⟩:=wv
    have mid:=D.finer (D.hits w (D.inside (ks wk)) (ball w (min d b)) (ball_mem_nhds _ (lt_min dp bp)))
    refine ⟨r,rp,t,tp,?_⟩
    filter_upwards [first,last,mid] with i f g ⟨m,here⟩ p q hp hq
    exact (f p m hp (ball_subset_ball (min_le_left _ _) here)).trans (g m q (ball_subset_ball (min_le_right _ _) here) hq)
  have shift {z w:E3} (zw:rel z w) : ∃r>0,∀w'∈ball w r,rel z w' := by
    obtain ⟨b,bp,t,tp,get⟩:=zw
    refine ⟨t/2,half_pos tp,?_⟩
    intro w' near
    refine ⟨b,bp,t/2,half_pos tp,get.mono ?_⟩
    intro i law p q pb qb
    apply law p q pb
    exact (dist_triangle (Y i q) w' w).trans_lt (by linarith only [mem_ball.mp qb,mem_ball.mp near])
  let A:Set K:={z | rel x z.val}
  have openA:IsOpen A:=Metric.isOpen_iff.mpr (by
    intro z az
    obtain ⟨r,rp,close⟩:=shift az
    exact ⟨r,rp,fun t ht=>close t (show dist t.val z.val<r from ht)⟩)
  have openC:IsOpen Aᶜ:=Metric.isOpen_iff.mpr (by
    intro z az
    obtain ⟨r,rp,close⟩:=shift (self z z.property)
    refine ⟨r,rp,?_⟩
    intro t near yes
    exact az (trans t.property yes (symm (close t (show dist t.val z.val<r from near)))))
  let _ : PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp connected
  have whole:A=univ:=(show IsClopen A from ⟨isOpen_compl_iff.mp openC,openA⟩).eq_univ ⟨⟨x,xk⟩,self x xk⟩
  have mem:(⟨y,yk⟩:K)∈A:=whole ▸ mem_univ _
  exact mem

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.all_original_samples_near_any_two_points_of_a_preconnected_part_of_the_curvature_singular_set_can_be_joined_inside_every_open_spatial_corridor_containing_it
