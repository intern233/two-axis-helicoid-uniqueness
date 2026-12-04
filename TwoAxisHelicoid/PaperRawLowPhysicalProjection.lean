import TwoAxisHelicoid.PaperRawExponentiallyControlledLogDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The actual low part of the embedded physical leaf has locally invertible planar projection in the Euclidean subspace topology. -/
theorem raw_original_axis_low_physical_projection_local_homeomorph
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    {C R₀:ℝ}(cp:0<C)(quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (P:E3→L[ℝ]ℂ)(np:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    : ∃δ:ℝ,0 < δ ∧ IsLocalHomeomorphOn (fun y:↥(A.leaf m)=>P (y:E3))
        {y|inner ℝ (y:E3) m < δ*‖P y‖}:=by
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let M:=IntrinsicBlowdownLeaf A m
  let X:M→E3:=IntrinsicBlowdownLeaf.position
  have emb:Topology.IsEmbedding X:=A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2)
    hits N nc unit orth (fun y hy=>(side y hy).2)
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  let h:=T ∘ X
  let p:=P ∘ X
  have hp(v:M):0<h v:=by change 0<T (X v);rw [act];exact (side _ v.mem_leaf).1
  obtain ⟨K,kp,sl⟩:=A.quadratic_decay_uniform_log_height_slope cp quad shrinks finer iso hits outside
  let δ:=K⁻¹
  have loc:IsLocalHomeomorphOn p {v:M|h v<δ*‖p v‖}:=by
    apply A.intrinsic_transverse_projection_locally_homeomorphic reg P
    intro v hv u hu zero
    have low:K*h v<‖X v‖:=by
      have b:=mul_lt_mul_of_pos_left (show h v<K⁻¹*‖P (X v)‖ from hv) kp
      exact (by simpa only [←mul_assoc,mul_inv_cancel₀ kp.ne',one_mul] using b : K*h v<‖P (X v)‖).trans_le (np _)
    have hy:X v≠0:=by intro e;have t:=hp v;change 0<T (X v) at t;rw [e,map_zero] at t;exact lt_irrefl _ t
    have leq:A.leaf (X v)=A.leaf m:=(A.leaf_eq_or_disjoint _ _).resolve_right
      (fun bad=>Set.disjoint_left.mp bad (A.mem_leaf_self _) v.mem_leaf)
    have bd:=sl (X v) (A.leaf_subset_regular reg v.mem_leaf) hy m (fun y hy=>(side y (leq ▸ hy)).1) u hu
    have bs:=split (coordinateToEuclidean u)
    rw [zero,norm_zero,zero_add] at bs
    by_contra bad
    have nz:coordinateToEuclidean u≠0:=fun eq=>bad (by
      have t:=congrArg surfaceCartesianEquiv eq;simpa only [surfaceCartesian_toEuclidean,map_zero] using t)
    have lt:=mul_lt_mul_of_pos_right low (norm_pos_iff.mpr nz)
    have ge:=mul_le_mul_of_nonneg_left bs (norm_nonneg (X v))
    change K*T (X v)*_<_ at lt
    rw [act] at lt
    linarith
  let e:M ≃ₜ ↥(A.leaf m):={
    toFun:=fun v=>⟨X v,v.mem_leaf⟩
    invFun:=fun y=>⟨y.val,y.2⟩
    left_inv:=fun v=>IntrinsicBlowdownLeaf.ext rfl
    right_inv:=fun y=>Subtype.ext rfl
    continuous_toFun:=emb.continuous.subtype_mk _
    continuous_invFun:=emb.continuous_iff.mpr continuous_subtype_val }
  refine ⟨δ,inv_pos.mpr kp,?_⟩
  let U:={y:↥(A.leaf m)|inner ℝ (y:E3) m < δ*‖P y‖}
  have maps:MapsTo e.symm U {v:M|h v < δ*‖p v‖}:=by
    intro y hy
    change T (y:E3) < δ*‖P (y:E3)‖
    rw [act];exact hy
  exact loc.comp e.symm.isOpenEmbedding.isLocalHomeomorph.isLocalHomeomorphOn maps
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_low_physical_projection_local_homeomorph
