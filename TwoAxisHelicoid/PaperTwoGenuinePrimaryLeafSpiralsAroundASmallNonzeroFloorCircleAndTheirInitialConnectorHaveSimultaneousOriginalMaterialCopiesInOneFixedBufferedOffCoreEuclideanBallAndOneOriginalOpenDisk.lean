import TwoAxisHelicoid.PaperEveryConnectedCompactNetworkOnOneTrueNonflatPrimaryLeafInsideAnOffCoreBallLiftsUniformlyIntoOneAndTheSameGenuineOriginalOpenDiskWithItsExactNearestPointLabels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A small bottom circle centered away from the core, two true uniformly bounded lifted turn families in one primary halfspace leaf, and an otherwise unrestricted initial material connector all fit in one fixed off-core ball. Every finite pair of turn histories and the connector lift jointly into a single genuine original open disk. -/
theorem FirstMergerRawBlowdown.two_same_leaf_spirals_around_an_off_core_floor_disk_and_a_fixed_connector_have_simultaneous_original_copies_in_one_fixed_buffered_euclidean_ball_and_one_genuine_material_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n x w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(xf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ n x))
    (floor:inner ℝ n w=0)(β:C(unitInterval,E3)){ρ M:ℝ}(rp:0≤ρ)(away:ρ<‖w‖)
    (foot:∀t,inner ℝ n (β t)=0 ∧ dist (β t) w≤ρ)
    (z u:ℕ→E3)(γ χ:ℕ→C(unitInterval,E3))
    (zg:∀k,z k∈range (γ k) ∧ z (k+1)∈range (γ k))(ug:∀k,u k∈range (χ k) ∧ u (k+1)∈range (χ k)):
    let H:=innerSL ℝ n
    let P:=concentrationPlaneProjection flat.1
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    (∀k t,γ k t∈D.atlas.leaf x ∧ χ k t∈D.atlas.leaf x ∧ P (γ k t)=P (β t) ∧ P (χ k t)=P (β t) ∧ H (χ k t)≤M ∧ H (γ k t)≤M)→
    ∃(δ:Path (z 0) (u 0))(c:E3)(r R:ℝ),0<r ∧ r<R ∧ R<‖c‖ ∧
      (∀t,δ t∈D.atlas.leaf x∩ball c r) ∧ (∀k t,γ k t∈ball c r ∧ χ k t∈ball c r) ∧
      ∀m:ℕ,∃(K U:Set E3)(π:ℕ→E3→s.carrier),IsCompact K ∧ IsPreconnected K ∧ K⊆D.atlas.leaf x∩ball c r ∧ range δ⊆K ∧
        (∀k < m,range (γ k)⊆K ∧ range (χ k)⊆K) ∧ IsOpen U ∧ K⊆U ∧
        TendstoUniformlyOn (fun i t=>X i (π i t)) id (D.l:Filter ℕ) K ∧ (∀i t p,dist t (X i (π i t))≤dist t (X i p)) ∧
        ∀ᶠ i in (D.l:Filter ℕ),ContinuousOn (π i) U ∧
          let E:=connectedComponentIn ((X i) ⁻¹' ball c R) (π i (z 0))
          Nonempty (E≃ₜcomplexUnitDisk) ∧ (∀v∈K,π i v∈E) ∧ ∀v∈K,∀p∈K,JoinedIn E (π i v) (π i p):=by
  classical
  intro H P X trace
  have positive:∀v∈D.atlas.leaf x,0<H v:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    intro v hv;change 0 < inner ℝ n v;rw [real_inner_comm];exact all _ hv
  have zl(k:ℕ):z k∈D.atlas.leaf x:=by obtain ⟨t,h⟩:=(zg k).1;exact h ▸ (trace k t).1
  have ul(k:ℕ):u k∈D.atlas.leaf x:=by obtain ⟨t,h⟩:=(ug k).1;exact h ▸ (trace k t).2.1
  obtain ⟨_,_,j,_,_,_,_⟩:=D.the_physical_disk_of_any_actual_leaf_through_a_nonflat_height_is_closed_at_all_nonflat_heights_and_is_proper_over_all_compact_subsets_of_their_union flat xr xf
  have disk:IsPathConnected complexUnitDisk:=(convex_ball (0:ℂ) 1).isPathConnected ⟨0,mem_ball_self (by norm_num)⟩
  let _ : PathConnectedSpace RiemannUnitDisk:=isPathConnected_iff_pathConnectedSpace.mp disk
  let _ : PathConnectedSpace (D.atlas.leaf x):=j.pathConnectedSpace
  obtain ⟨link⟩:=PathConnectedSpace.joined (⟨z 0,zl 0⟩:D.atlas.leaf x) ⟨u 0,ul 0⟩
  let δ:Path (z 0) (u 0):=link.map continuous_subtype_val
  have δl(t:unitInterval):δ t∈D.atlas.leaf x:=(link t).property
  obtain ⟨c,r,R,rpos,margin,off,capture,all⟩:=one_euclidean_ball_disjoint_from_the_origin_contains_with_a_fixed_margin_an_arbitrary_strictly_positive_compact_set_and_all_bounded_positive_vertical_lifts_of_a_floor_disk_away_from_the_origin flat.1 floor rp away (M:=M) (isCompact_range δ.continuous) (range_nonempty δ) (by rintro _ ⟨t,rfl⟩;exact positive _ (δl t))
  have land(t:unitInterval)(y:E3)(own:y∈D.atlas.leaf x)(pr:P y=P (β t))(bound:H y≤M):y∈ball c r:=by
    have eq:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot flat.1 y (β t) pr
    rw [(foot t).1,sub_zero] at eq
    exact eq ▸ all _ (foot t).1 (foot t).2 _ ⟨(positive y own).le,bound⟩
  have both(k:ℕ)(t:unitInterval):γ k t∈ball c r ∧ χ k t∈ball c r:=by
    obtain ⟨a,b,c,d,e,f⟩:=trace k t
    exact ⟨land t _ a c f,land t _ b d e⟩
  have δin(t:unitInterval):δ t∈D.atlas.leaf x∩ball c r:=⟨δl t,capture (mem_range_self _)⟩
  refine ⟨δ,c,r,R,rpos,margin,off,δin,both,?_⟩
  have z₀:z 0∈range δ:=⟨0,δ.source⟩
  have u₀:u 0∈range δ:=⟨1,δ.target⟩
  have make(m:ℕ):∃K:Set E3,IsCompact K ∧ IsPreconnected K ∧ K⊆D.atlas.leaf x∩ball c r ∧ range δ⊆K ∧
      (∀k < m,range (γ k)⊆K ∧ range (χ k)⊆K) ∧ z m∈K ∧ u m∈K:=by
    induction m with
    | zero=>exact ⟨range δ,isCompact_range δ.continuous,isPreconnected_range δ.continuous,by rintro _ ⟨t,rfl⟩;exact δin t,Subset.rfl,fun k h=>(Nat.not_lt_zero k h).elim,z₀,u₀⟩
    | succ m ih=>
      obtain ⟨K,kc,conn,ins,old,tracks,zm,um⟩:=ih
      let K':=K∪range (γ m)∪range (χ m)
      have ksub:K⊆K':=fun _ h=>Or.inl (Or.inl h)
      have gs:range (γ m)⊆K':=fun _ h=>Or.inl (Or.inr h)
      have us:range (χ m)⊆K':=fun _ h=>Or.inr h
      have pre:=IsPreconnected.union (z m) zm (zg m).1 conn (isPreconnected_range (γ m).continuous)
      refine ⟨K',(kc.union (isCompact_range (γ m).continuous)).union (isCompact_range (χ m).continuous),IsPreconnected.union (u m) (Or.inl um) (ug m).1 pre (isPreconnected_range (χ m).continuous),?_,old.trans ksub,?_,gs (zg m).2,us (ug m).2⟩
      · rintro y ((hy|⟨t,rfl⟩)|⟨t,rfl⟩)
        · exact ins hy
        · exact ⟨(trace m t).1,(both m t).1⟩
        · exact ⟨(trace m t).2.1,(both m t).2⟩
      · intro k h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with before|rfl
        · exact ⟨(tracks k before).1.trans ksub,(tracks k before).2.trans ksub⟩
        · exact ⟨gs,us⟩
  intro m
  obtain ⟨K,kc,conn,ins,dInside,tracks,_,_⟩:=make m
  obtain ⟨U,π,op,inc,uniform,near,event⟩:=D.every_connected_compact_network_on_one_genuine_primary_nonflat_leaf_in_a_buffered_off_core_ball_has_simultaneous_uniform_actual_material_lifts_entirely_in_one_true_original_open_disk_component flat xr xf kc conn (dInside z₀) (fun _ hz=>(ins hz).1) (fun _ hz=>(ins hz).2) margin off
  exact ⟨K,U,π,kc,conn,ins,dInside,tracks,op,inc,uniform,near,event⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.two_same_leaf_spirals_around_an_off_core_floor_disk_and_a_fixed_connector_have_simultaneous_original_copies_in_one_fixed_buffered_euclidean_ball_and_one_genuine_material_disk

