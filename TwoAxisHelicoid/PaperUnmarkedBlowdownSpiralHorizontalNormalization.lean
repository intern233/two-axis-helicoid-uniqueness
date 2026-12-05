import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralOrderedMinimalSections
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

private theorem history_of_bands {X:Type*}(leaf:X→Set X)(S:Set X)(H:X→ℝ)(E:X→X→Prop)(z:ℕ→X)
    (hpos:∀i,0<H (z i))(dec:StrictAnti (H ∘ z))(lim:Tendsto (H ∘ z) atTop (𝓝 0))(eqleaf:∀{u v},E u v→leaf v=leaf u):
    let B:=fun i:ℕ=>{q:X|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
    (B 0).Finite→(∀i,∃e:B i≃B (i+1),∀q,E q.val (e q).val)→(∀p∈S,H p<H (z 0)→∃i,p∈B i)→HasFiniteCofinalOrderedLeafReturnHistories leaf S H E z:=by
  intro B finite step cover
  obtain ⟨T,start,edges,equi,null,sub⟩:=an_exact_finite_ordered_fiber_band_transport_splits_the_entire_bottom_fiber_into_finitely_many_cofinal_true_return_orbits H S E z hpos dec lim finite step cover
  refine ⟨finite,T,start,edges,equi,?_,null,sub⟩
  intro v i
  induction i with
  | zero=>rw [start]
  | succ i ih=>exact (eqleaf (edges v i)).trans ih

theorem the_whole_low_fiber_above_a_regular_round_face_column_is_the_union_of_finitely_many_genuine_same_leaf_return_histories_and_each_sequence_tending_to_the_floor_has_one_fixed_row_subsequence
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
    ∃η>0,∀δ>0,∃z:ℕ→E3,0<H (z 0) ∧ H (z 0)<δ ∧ StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
      ∃E:E3→E3→Prop,(E=D.positiveFacePathReturn flat β η ∨ E=Function.swap (D.positiveFacePathReturn flat β η)) ∧
        HasFiniteCofinalOrderedLeafReturnHistories D.atlas.leaf S H E z:=by
  classical
  intro P H τ R c inside σ regular level circle β S
  obtain ⟨η,ep,all⟩:=D.the_turns_of_a_fixed_positive_primary_gap_leaf_about_any_basal_singularity_force_one_handedness_on_the_whole_lower_support_and_preserve_one_exact_positive_finite_full_fiber_rank_at_all_depths flat ws wh xr xp gap inside σ regular level circle
  refine ⟨η,ep,?_⟩
  intro δ dp
  obtain ⟨z,top,marks,dec,lim,E,dir,zedges,one,N,Np,counts,steps,covers⟩:=all δ dp
  let B(i:ℕ):={q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  have hpos(i:ℕ):0<H (z i):=(marks i).2.2.2
  have step(i:ℕ):∃g:B i≃B (i+1),∀q,E q.val (g q).val:=by
    obtain ⟨g,ok,_⟩:=steps i
    exact ⟨g,ok⟩
  have eql {u v:E3}(turn:D.positiveFacePathReturn flat β η u v):D.atlas.leaf v=D.atlas.leaf u:=by
    obtain ⟨γ,g0,g1,track⟩:=turn
    have mem:v∈D.atlas.leaf u:=by simpa only [g1] using (track 1).2.1
    exact (D.atlas.leaf_eq_or_disjoint _ _).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) mem)
  refine ⟨z,hpos 0,top,dec,lim,E,dir,history_of_bands D.atlas.leaf S H E z hpos dec lim ?_ (counts 0).1 step (fun p ps pt=>(covers p ps pt).exists)⟩
  intro u v edge
  rcases dir with forward|backward
  · rw [forward] at edge
    exact eql edge
  · rw [backward] at edge
    exact (eql edge).symm
end

section
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff

theorem on_every_regular_round_column_one_genuine_descending_orbit_of_the_fixed_primary_leaf_has_a_nonempty_open_interval_of_distinct_finite_cluster_values_of_its_single_global_physical_conjugate
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (gap:∀d∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)) ∧ range (fun v:complexUnitDisk=>Z (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=H (Z v) ∧ (F v).im=φ (Z v)) ∧ ContinuousOn φ Λ ∧
    ∀w∈D.P,inner ℝ w n=0→
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    ∀δ>0,∃η>0,∃Y:ℕ→E3,H (Y 0)<δ ∧ (∀k,Y k∈Λ ∧ P (Y k)=P (σ 1) ∧ 0<H (Y k)) ∧ StrictAnti (H ∘ Y) ∧ Tendsto (H ∘ Y) atTop (𝓝 0) ∧
      ((∀k,D.positiveFacePathReturn flat β η (Y k) (Y (k+1))) ∨ (∀k,D.positiveFacePathReturn flat β η (Y (k+1)) (Y k))) ∧
      ∃b r:ℝ,0<r ∧ ∀v∈ball b r,∃k:ℕ→ℕ,StrictMono k ∧ Tendsto (fun j=>φ (Y (k j))) atTop (𝓝 v):=by
  classical
  intro P H Λ
  obtain ⟨Z,F,φ,emb,ran,geo,an,rep,cont,reach⟩:=D.one_genuine_global_physical_conjugate_of_each_fixed_positive_primary_gap_leaf_has_every_real_number_as_a_cluster_value_on_every_prescribed_regular_exact_bottom_fiber flat xr xp gap
  refine ⟨Z,F,φ,emb,ran,geo,an,rep,cont,?_⟩
  intro w ws wh τ R c inside σ reg height circle β δ dp
  let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
  obtain ⟨η,ep,all⟩:=D.the_whole_low_fiber_above_a_regular_round_face_column_is_the_union_of_finitely_many_genuine_same_leaf_return_histories_and_each_sequence_tending_to_the_floor_has_one_fixed_row_subsequence flat ws wh xr xp gap inside σ reg height circle
  obtain ⟨z,zp,low,_,_,E,dir,finite,T,_,edges,equis,own,null,sub⟩:=all δ dp
  let B(i:ℕ):={q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  have mem(v:B 0)(i:ℕ):T v i∈B i:=by
    obtain ⟨e,id⟩:=equis i
    exact id v ▸ (e v).property
  let I:={v:B 0|D.atlas.leaf v.val=Λ}
  let _ : Finite (B 0):=finite.to_subtype
  let _ : Finite I:=inferInstance
  let labels(i:I)(k:ℕ):ℝ:=φ (T i.val k)
  have hit(v:ℝ):∃i:I,∃k:ℕ→ℕ,Tendsto k atTop atTop ∧ Tendsto (labels i ∘ k) atTop (𝓝 v):=by
    obtain ⟨q,qm,qc,fc⟩:=reach v (σ 1) (reg _) (height _)
    have hc:Tendsto (H ∘ q) atTop (𝓝 0):=(height 1) ▸ H.continuous.continuousAt.tendsto.comp qc
    obtain ⟨N,lower⟩:=eventually_atTop.mp (hc (Iio_mem_nhds zp))
    let k(i:ℕ):=N+i
    have inc:StrictMono k:=fun _ _ ht=>Nat.add_lt_add_left ht N
    have posY:∀y∈Λ,0<H y:=by
      have pos:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
      intro y hy;change 0 < inner ℝ n y;rw [real_inner_comm];exact pos _ hy
    have band(i:ℕ):(q ∘ k) i∈S ∧ H ((q ∘ k) i)<H (z 0):=by
      obtain ⟨land,eq⟩:=qm (k i)
      exact ⟨⟨(D.atlas.leaf_subset_regular xr land).1,eq,posY _ land⟩,lower _ (Nat.le_add_right _ _)⟩
    obtain ⟨j,f,g,im,cof,track⟩:=sub (q ∘ k) band (hc.comp inc.tendsto_atTop)
    have lands:T j (g 0)∈Λ:=track 0 ▸ (qm (k (f 0))).1
    have lref:D.atlas.leaf (T j (g 0))=Λ:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) lands)
    let i:I:=⟨j,(own j (g 0)).symm.trans lref⟩
    refine ⟨i,g,cof,((fc.comp inc.tendsto_atTop).comp im.tendsto_atTop).congr (fun m=>congrArg φ (track m))⟩
  obtain ⟨j,b,r,rp,interval⟩:=a_finite_family_of_true_turn_histories_covering_every_finite_cluster_label_has_one_fixed_row_revisiting_every_value_in_a_nonempty_open_interval labels hit
  let Y:=T j.val
  have mark(i:ℕ):Y i∈Λ ∧ P (Y i)=P (σ 1) ∧ 0<H (Y i):=by
    have eq:D.atlas.leaf (Y i)=Λ:=(own j.val i).trans j.property
    exact ⟨eq ▸ D.atlas.mem_leaf_self _,(mem j.val i).1.2⟩
  have anti:StrictAnti (H ∘ Y):=strictAnti_nat_of_succ_lt (fun i=>(mem j.val (i+1)).2.2.trans_le (mem j.val i).2.1)
  refine ⟨η,ep,Y,(mem j.val 0).2.2.trans low,mark,anti,null _,?_,b,r,rp,interval⟩
  rcases dir with h|h
  · exact Or.inl (fun k=>h ▸ edges j.val k)
  · right
    intro k
    have e:=edges j.val k
    rw [h] at e
    exact e
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem the_canonical_central_plane_of_any_raw_blowdown_has_regular_origin_centered_round_circuits_at_arbitrarily_large_physical_radii
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(B:ℝ):
    let P:=concentrationPlaneProjection flat.1
    ∃R>max B 0,∃σ:C(Circle,E3),∀u,σ u∉D.P ∧ inner ℝ n (σ u)=0 ∧ P (σ u)=R • (u:ℂ) := by
  intro P
  have bad:=(flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a D.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside flat).image (fun x:E3=>‖P x‖)
  obtain ⟨R,good,large⟩:=(bad.dense_compl ℝ).exists_mem_open (isOpen_Ioi (a:=max B 0)) ⟨max B 0+1,by simp⟩
  have rp:0<R:=(le_max_right B 0).trans_lt large
  let J:=concentrationPlaneInclusion flat.1
  let σ:C(Circle,E3):=⟨fun u=>J (R • (u:ℂ)),J.continuous.comp (show Continuous (fun u:Circle=>R • (u:ℂ)) by fun_prop)⟩
  refine ⟨R,large,σ,?_⟩
  intro u
  have pr:P (σ u)=R • (u:ℂ):=(concentrationPlaneProjection_properties flat.1).1 _
  have ht:inner ℝ (σ u) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 (R • (u:ℂ))).property
  refine ⟨?_,(real_inner_comm (σ u) n).trans ht,pr⟩
  intro singular
  apply good
  refine ⟨σ u,⟨singular,ht⟩,?_⟩
  change ‖P (σ u)‖=R
  rw [pr,norm_smul,Real.norm_of_nonneg rp.le]
  simp
end

section
set_option maxHeartbeats 1100000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem each_fixed_primary_gap_leaf_has_a_genuine_ordered_exterior_log_spiral_retaining_on_its_exact_full_turn_marks_a_nonempty_interval_of_cluster_values_of_its_global_harmonic_conjugate
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(V:ℂ→E3)(f:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)) ∧ range (fun w:complexUnitDisk=>V (w:ℂ))=Λ ∧
      (∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)) ∧
      AnalyticOnNhd ℂ f complexUnitDisk ∧ (∀w∈complexUnitDisk,(f w).re=H (V w) ∧ (f w).im=φ (V w)) ∧ ContinuousOn φ Λ ∧
    ∀T:ℝ,∀ε>0,∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y:C(ℂ,E3),∃C>0,
    let m:=fun i:ℕ=>Y ⟨0,k*(i:ℝ)⟩
    (∀z,Y z∈Λ) ∧ StrictAnti (H ∘ m) ∧ Tendsto (H ∘ m) atTop (𝓝 0) ∧
    (∀z:ℂ,0≤z.re → 0≤z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ 0<H (Y (z+k • I)) ∧ H (Y (z+k • I))<H (Y z) ∧
      H (Y z)<ε*R*Real.exp (z.re/2) ∧ H (Y z)≤C*Real.exp (z.re/2)*H (m ⌊z.im/k⌋₊)) ∧
    ∃b r:ℝ,0<r ∧ ∀v∈ball b r,∃j:ℕ→ℕ,StrictMono j ∧ Tendsto (fun i=>φ (m (j i))) atTop (𝓝 v):=by
  intro P H Λ
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  obtain ⟨V,f,φ,emb,ran,geo,an,rep,cφ,rec⟩:=D.on_every_regular_round_column_one_genuine_descending_orbit_of_the_fixed_primary_leaf_has_a_nonempty_open_interval_of_distinct_finite_cluster_values_of_its_single_global_physical_conjugate flat xr xp gap
  refine ⟨V,f,φ,emb,ran,geo,an,rep,cφ,?_⟩
  intro T ε ep
  obtain ⟨B,bp,d,dp,C,cp,extend⟩:=any_prescribed_sufficiently_low_descending_sequence_of_genuine_full_angular_turns_extends_as_a_coherent_strictly_ordered_family_of_marked_exterior_strips D flat normal
  let S:=max T (max B ‖P w‖)
  obtain ⟨R,far,σ,circ⟩:=the_canonical_central_plane_of_any_raw_blowdown_has_regular_origin_centered_round_circuits_at_arbitrarily_large_physical_radii D flat S
  have br:B<R:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have wn:‖P w‖<R:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have rp:=bp.trans br
  let δ:=min (inner ℝ x n) (min (d*R) (ε*R/C))
  have δp:0<δ:=lt_min xp (lt_min (mul_pos dp rp) (div_pos (mul_pos ep rp) cp))
  let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
  obtain ⟨η,_,y,y0,ym,decr,null,returns,cl⟩:=rec w ws wh (c:=0) (by simpa using wn) σ (fun u=>(circ u).1) (fun u=>(circ u).2.1) (fun u=>by simpa only [zero_add] using (circ u).2.2) δ δp
  obtain ⟨k,ak,γ,turns⟩:=any_coherently_oriented_round_return_history_on_one_true_leaf_has_marked_continuous_full_turns_with_one_fixed_signed_angular_increment D flat β y (fun i=>(ym i).1) (fun t=>(circ (τ t)).2.2) returns
  have kn:k≠0:=by intro z;rw [z,abs_zero] at ak;linarith only [Real.pi_pos,ak]
  have phase:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  have lim(i:ℕ):H (y i)<δ:=(decr.antitone (Nat.zero_le i)).trans_lt y0
  have ceiling(i:ℕ):C*H (y i)<ε*R:=by
    have z:=(lim i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [mul_comm C] using (lt_div_iff₀ cp).mp z
  obtain ⟨G,start,edge,field⟩:=extend x xr (gap _ ⟨xp,le_rfl⟩) br ak γ (fun i t=>(turns i).2.2 t) (fun i=>⟨(turns i).2.1.trans (turns (i+1)).1.symm,by change inner ℝ (γ (i+1) 0) n < inner ℝ (γ i 0) n;rw [(turns (i+1)).1,(turns i).1,act,act];exact decr (Nat.lt_succ_self i)⟩) (by
    intro i
    change ¬IsFlatBlowdownPlane D.atlas n (inner ℝ (γ i 0) n) ∧ inner ℝ (γ i 0) n∈Ioo (0:ℝ) (d*R)
    rw [(turns i).1,act]
    exact ⟨gap _ ⟨(ym i).2.2,((lim i).trans_le (min_le_left _ _)).le⟩,(ym i).2.2,(lim i).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  obtain ⟨Y,land,marks,all⟩:=matched_strictly_ordered_radial_turns_glue_to_a_single_logarithmic_quadrant_retaining_the_original_index_of_every_full_turn_and_every_seed_dependent_height_bound P H kn phase (H ∘ y) G edge (by
    intro i u t
    simpa only [act,(turns i).1,Function.comp_apply] using field i u t)
  have yz(i:ℕ):Y ⟨0,k*(i:ℝ)⟩=y i:=by
    have hh:=((marks i ⟨0,show 0≤(0:ℝ) from le_rfl⟩ 0).trans (start i 0)).trans (turns i).1
    simpa using hh
  refine ⟨R,max_lt (((le_max_left _ _).trans (le_max_left _ _)).trans_lt far) rp,k,ak,Y,C,cp,?_⟩
  intro m
  have me:m=y:=funext yz
  rw [me]
  refine ⟨land,decr,null,?_,cl⟩
  intro z a b
  obtain ⟨p,pos,ord,ht⟩:=all z a b
  exact ⟨p,pos,ord,ht.trans_lt (by
    change C*Real.exp (z.re/2)*H (y ⌊z.im/k⌋₊)<ε*R*Real.exp (z.re/2)
    calc
      _=(C*H (y ⌊z.im/k⌋₊))*Real.exp (z.re/2):=by ring
      _< _:=mul_lt_mul_of_pos_right (ceiling _) (Real.exp_pos _)),ht⟩
end

section
set_option maxHeartbeats 1400000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem one_true_exterior_spiral_simultaneously_has_a_genuine_ordered_minimal_full_turn_pair_on_its_two_sided_continuation_and_an_interval_of_physical_companion_cluster_values_under_all_bounded_radial_and_phase_displacements
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(V:ℂ→E3)(f:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)) ∧ range (fun w:complexUnitDisk=>V (w:ℂ))=Λ ∧
      (∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)) ∧
      AnalyticOnNhd ℂ f complexUnitDisk ∧ (∀w∈complexUnitDisk,(f w).re=H (V w) ∧ (f w).im=φ (V w)) ∧ ContinuousOn φ Λ ∧
    ∀T:ℝ,∀ε>0,∃L≥(1:ℝ),∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y:C(ℂ,E3),∃E:ℂ→E3,∃C>0,
    let U:=primarySignedAngularDomain L k
    let m(i:ℕ):=Y ⟨0,k*(i:ℝ)⟩
    let g(z:ℂ):=H (E z)/R
    (∀z,Y z∈Λ) ∧ StrictAnti (H ∘ m) ∧ Tendsto (H ∘ m) atTop (𝓝 0) ∧
    (∀z:ℂ,0≤z.re → 0≤z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧
       0<H (Y (z+k • I)) ∧ H (Y (z+k • I))<H (Y z) ∧ H (Y z)<ε*R*Real.exp (z.re/2) ∧
       H (Y z)≤C*Real.exp (z.re/2)*H (m ⌊z.im/k⌋₊)) ∧
    ContinuousOn E U ∧ (∀z∈U,E z∈Λ ∧ P (E z)=Complex.exp z*(R:ℂ) ∧
       H (E z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)) ∧ (0≤z.im/k → E z=Y z)) ∧
    CMLogSeparationPair (fun z=>g (z+k • I)) g U ∧ CMLogSeparationPair (fun _=>0) g U ∧
    ∃b r:ℝ,0<r ∧ ∀v∈ball b r,∃j:ℕ→ℕ,StrictMono j ∧ Tendsto (fun i=>φ (m (j i))) atTop (𝓝 v) ∧
       ∀{S:ℝ}(u t:ℕ→ℝ),(∀l,0<u l ∧ u l≤S ∧ t l∈Icc (0:ℝ) 1) →
         Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v):=by
  intro P H Λ
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  have nf:=gap _ ⟨xp,le_rfl⟩
  obtain ⟨L,lp,B,bp,d,dp,extend⟩:=any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation D flat normal
  obtain ⟨B₁,b₁,d₁,d₁p,pairs⟩:=two_ordered_genuine_shallow_primary_sections_in_exponential_projection_coordinates_form_a_small_slope_logarithmic_minimal_pair_on_their_whole_open_domain D flat normal
  obtain ⟨B₂,b₂,d₂,d₂p,drift⟩:=the_prescribed_global_physical_conjugate_on_any_true_low_exterior_spiral_differs_by_a_vanishing_term_on_all_bounded_displacements_of_its_descending_turn_marks D flat normal
  obtain ⟨V,f,φ,emb,ran,geo,an,rep,cφ,initial⟩:=each_fixed_primary_gap_leaf_has_a_genuine_ordered_exterior_log_spiral_retaining_on_its_exact_full_turn_marks_a_nonempty_interval_of_cluster_values_of_its_global_harmonic_conjugate D flat normal ws wh xr xp gap
  refine ⟨V,f,φ,emb,ran,geo,an,rep,cφ,?_⟩
  intro T ε ep
  let δ:=min (min ε d) (min d₁ d₂)/2
  have mp:0< min (min ε d) (min d₁ d₂):=lt_min (lt_min ep dp) (lt_min d₁p d₂p)
  have δp:0<δ:=half_pos mp
  have ls:δ< min (min ε d) (min d₁ d₂):=half_lt_self mp
  have de:=ls.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have dd:=ls.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have da:=ls.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have db:=ls.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R,far,k,ak,Y,C,cp,land,anti,null,graph,cl⟩:=initial (max (max T B) (max B₁ B₂)) δ δp
  have rp:0<R:=(le_max_right _ _).trans_lt far
  have br:B<R:=((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt far
  have br₁:B₁<R:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have br₂:B₂<R:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  obtain ⟨E,ce,ef⟩:=extend x xr nf br ⟨δp,dd⟩ kn per Y land (by
    intro z zr zi
    obtain ⟨p,a,b,c,_⟩:=graph z zr zi
    simpa only [act] using And.intro p (And.intro a (And.intro b c.le)))
  let U:=primarySignedAngularDomain L k
  let shift(z:ℂ):=z+k • I
  have inside:MapsTo shift U U:=fun _ hz=>primarySignedAngularDomain_turn kn hz
  have cs:Continuous shift:=continuous_id.add continuous_const
  have widen(q:ℝ):δ*R*Real.exp q≤ε*R*Real.exp q:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right de rp.le) (Real.exp_pos _).le
  have pj(z:ℂ)(hz:z∈U):E z∈Λ ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ B₁<‖P (E z)‖ ∧ inner ℝ (E z) n∈Ioo (0:ℝ) (d₁*‖P (E z)‖):=by
    obtain ⟨land,p,lo,_,_⟩:=ef z hz
    have zr:0≤z.re:=by have s:=primarySignedAngularDomain_real hz;linarith
    have nr:‖P (E z)‖=Real.exp z.re*R:=by rw [p,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
    refine ⟨land,p,nr ▸ br₁.trans_le (le_mul_of_one_le_left rp.le (Real.one_le_exp zr)),lo.1,lo.2.trans_lt ?_⟩
    rw [nr]
    calc
      δ*R*Real.exp (5*z.re/8) ≤ δ*R*Real.exp z.re:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg δp.le rp.le)
      _=δ*(Real.exp z.re*R):=by ring
      _< _:=mul_lt_mul_of_pos_right da (mul_pos (Real.exp_pos _) rp)
  have both:=pairs x xr nf rp (primarySignedAngularDomain_open L k) (E ∘ shift) E (ce.comp cs.continuousOn inside) ce (by
    intro A mem z hz
    rcases Set.mem_insert_iff.mp mem with e|e
    · rw [e];obtain ⟨m,pr,br,low⟩:=pj _ (inside hz)
      have e':Complex.exp (shift z)=Complex.exp z:=by simp only [shift,Complex.exp_add,Complex.real_smul,per,mul_one]
      exact ⟨m,pr.trans (by rw [e']),br,low⟩
    · rw [Set.mem_singleton_iff.mp e];exact pj z hz) (fun z hz=>(ef z hz).2.2.2.2)
  refine ⟨L,lp,R,max_lt (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt far) rp,k,ak,Y,E,C,cp,?_⟩
  intro U' m g
  refine ⟨land,anti,null,?_,ce,?_,?_,?_,?_⟩
  · intro z a b
    obtain ⟨p,s,t,c,j⟩:=graph z a b
    exact ⟨p,s,t,c.trans_le (widen _),j⟩
  · intro z hz
    obtain ⟨m,p,ht,eq,_⟩:=ef z hz
    change inner ℝ (E z) n∈Ioc (0:ℝ) (δ*R*Real.exp (5*z.re/8)) at ht
    rw [act] at ht
    exact ⟨m,p,⟨ht.1,ht.2.trans (widen _)⟩,eq⟩
  · simpa only [Function.comp_apply,act] using both.1
  · simpa only [Function.comp_apply,act] using both.2
  obtain ⟨b,r,rp',hit⟩:=cl
  refine ⟨b,r,rp',?_⟩
  intro v hv
  obtain ⟨j,ji,lim⟩:=hit v hv
  refine ⟨j,ji,lim,?_⟩
  intro S u t bounds
  have pos(i:ℕ):0≤H (m i):=by
    have zi:0≤(⟨0,k*(i:ℝ)⟩:ℂ).im/k:=by change 0≤k*(i:ℝ)/k;rw [mul_div_cancel_left₀ _ kn];exact i.cast_nonneg
    have q:=graph (⟨0,k*(i:ℝ)⟩:ℂ) le_rfl zi
    exact (q.2.1.trans q.2.2.1).le
  have ev:=drift x xr (by simpa only [act] using nf) V f φ emb ran geo an rep cφ br₂ δp db kn cp.le Y land anti.antitone pos null (by
    intro z a b
    obtain ⟨p,ps,lt,ht,hi⟩:=graph z a.le b.le
    exact ⟨p,ps.trans lt,ht,hi⟩) u t bounds
  have sum:=(ev.comp ji.tendsto_atTop).add lim
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using sum
end

section
set_option maxHeartbeats 2000000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem at_any_basal_singularity_of_a_raw_blowdown_a_positive_primary_leaf_without_an_intervening_flat_height_is_impossible_by_its_actual_recurrent_physical_conjugate
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):False:=by
  let P:=concentrationPlaneProjection flat.1
  let H:=innerSL ℝ n
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  obtain ⟨Z,F,φ,emb,ran,geo,an,rep,_,exist⟩:=one_true_exterior_spiral_simultaneously_has_a_genuine_ordered_minimal_full_turn_pair_on_its_two_sided_continuation_and_an_interval_of_physical_companion_cluster_values_under_all_bounded_radial_and_phase_displacements D flat normal ws wh xr xp gap
  obtain ⟨L,l1,R,r0,k,ak,Y,E,_,_,_,_,_,_,ce,ef,pair,nullPair,b₀,r,rp₀,recur⟩:=exist 0 1 zero_lt_one
  have rp:0<R:=by simpa using r0
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  let h:ℂ→ℝ:=fun z=>inner ℝ (E z) n
  let p:=materialCartesianSlopeOfLogHeight h R
  let U:=primarySignedAngularDomain L k
  have paid:=a_true_ordered_sublinear_spiral_of_an_embedded_harmonic_disk_has_a_global_holomorphic_horizontal_coordinate_and_a_single_deep_region_paying_any_prescribed_small_slope_and_relative_turn_budget D flat normal xr (gap _ ⟨xp,le_rfl⟩) (zero_lt_one.trans_le l1) rp (ε:=1) zero_lt_one kn per Z E emb ran geo ce (by
    intro z hz
    obtain ⟨land,proj,height,_⟩:=ef z hz
    exact ⟨land,proj,by simpa only [act] using height⟩) (by simpa only [act] using pair) (by simpa only [act] using nullPair)
  obtain ⟨W,U₀,Q,q1,b,η,C,ηp,cp,η8,budget,aw,ori,data⟩:=paid
  obtain ⟨j,inc,_,rec⟩:=recur b₀ (mem_ball_self rp₀)
  apply the_actual_global_disk_horizontal_coordinate_and_the_paid_true_spiral_budgets_on_any_deep_physical_signed_domain_exclude_every_finite_cluster_along_its_same_original_return_orbit Z E Y P (fun q=>inner ℝ q n) φ F W U₀ b rp U Q k (zero_lt_one.trans_le q1) ak η C ηp cp η8 budget emb (fun z hz=>⟨(geo z hz).1,(geo z hz).2.2⟩) an aw (fun z hz=>⟨(rep z hz).1.trans (act _).symm,(rep z hz).2⟩) ori ce
  · intro z hz
    obtain ⟨land,proj,height,_⟩:=ef z hz
    exact ⟨ran.symm ▸ land,proj,by simpa only [Function.comp_apply,act] using height.1⟩
  · exact data
  · exact fun z hz=>(ef z hz).2.2.2
  · exact ⟨j,b₀,inc,rec⟩
end

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.at_any_basal_singularity_of_a_raw_blowdown_a_positive_primary_leaf_without_an_intervening_flat_height_is_impossible_by_its_actual_recurrent_physical_conjugate
