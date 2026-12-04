import TwoAxisHelicoid.PaperGlobalRadialSheetFlow
import TwoAxisHelicoid.PaperRawSharpNormalHeightTilt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- For every positive sublinear power, the whole low part of the
actual original-axis leaf has a continuous outward log-radial extension
with that uniform power growth. All starting points and arbitrarily
large radii are covered by the same map. -/
theorem raw_normal_original_axis_global_outward_logarithmic_sheets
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
    (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)){β:ℝ}(bp:0<β)(b1:β<1):
    ∃θ:ℝ,0<θ ∧
      let V:={v:E3|v∈A.leaf m ∧ inner ℝ v m<θ*‖P v‖}
      ∃G:C(Ici (0:ℝ)×V,E3),(∀v:V,G (⟨0,by simp⟩,v)=v) ∧
        ∀(t:Ici (0:ℝ))(v:V),G (t,v)∈A.leaf m ∧ P (G (t,v))=Complex.exp ((t:ℝ):ℂ)*P v ∧
          inner ℝ (G (t,v)) m≤Real.exp (β*((t:ℝ)+1))*inner ℝ (v:E3) m:=by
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
  have ex:0<Real.exp β-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr bp)
  obtain ⟨η,ep,small⟩:=raw_normal_original_axis_low_log_graph_small_height_variation s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker ex
  have disks(v:M)(lo:h v<η*‖p v‖):∃F:C(closedBall (0:ℂ) 1,M),F ⟨0,by simp⟩=v ∧
      ∀z,p (F z)=Complex.exp z*p v ∧ h (F z)≤Real.exp β*h v:=by
    obtain ⟨F,F0,spec⟩:=small (X v) v.mem_leaf (by simpa only [h,p,comp_apply,act] using lo)
    let f:C(closedBall (0:ℂ) 1,M):=⟨fun z=>⟨F z,(spec z).1⟩,emb.continuous_iff.mpr F.continuous⟩
    refine ⟨f,IntrinsicBlowdownLeaf.ext F0,fun z=>⟨(spec z).2.1,?_⟩⟩
    change T (F z)≤Real.exp β*T (X v)
    rw [act,act]
    linarith [(abs_lt.mp (spec z).2.2).2]
  obtain ⟨θ,θp,F,F0,fe,endpt⟩:=continuous_radial_unit_step_of_low_disks p h (P.continuous.comp emb.continuous)
    (T.continuous.comp emb.continuous) hp (inv_pos.mpr kp) ep (Real.exp_pos β) (Real.exp_lt_exp.mpr b1) loc disks
  obtain ⟨G,G0,ge⟩:=global_outward_flow_of_radial_unit_steps p h hp bp F F0 fe endpt
  let U:={v:M|h v<θ*‖p v‖}
  let V:={v:E3|v∈A.leaf m ∧ inner ℝ v m<θ*‖P v‖}
  let f(v:V):M:=⟨v.1,v.2.1⟩
  let j(v:V):U:=⟨f v,by change T (v:E3)<θ*‖P v‖;rw [act];exact v.2.2⟩
  have cf:Continuous f:=emb.continuous_iff.mpr continuous_subtype_val
  have cj:Continuous j:=cf.subtype_mk _
  let R:C(Ici (0:ℝ)×V,E3):=⟨fun z=>X (G (z.1,j z.2)),
    emb.continuous.comp (G.continuous.comp (continuous_fst.prodMk (cj.comp continuous_snd)))⟩
  refine ⟨θ,θp,R,fun v=>congrArg X (G0 (j v)),fun t v=>⟨(G (t,j v)).mem_leaf,(ge t (j v)).1,?_⟩⟩
  change inner ℝ (X (G (t,j v))) m≤Real.exp (β*((t:ℝ)+1))*inner ℝ (X (j v)) m
  simpa only [h,comp_apply,act] using (ge t (j v)).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_global_outward_logarithmic_sheets
