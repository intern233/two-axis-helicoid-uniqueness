import TwoAxisHelicoid.PaperRawLowLeafHeightOscillation
import TwoAxisHelicoid.PaperCompareCentralLogChart
import TwoAxisHelicoid.PaperQuadraticCenteredGaussDisks
import TwoAxisHelicoid.PaperNormalPlaneProjectionEstimates
import TwoAxisHelicoid.PaperPositiveLeafLocalProjection
import TwoAxisHelicoid.PaperRelativeOscillationGradient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold

/-- In the isolated original-axis alternative with quadratic curvature
decay, the scale-invariant logarithmic derivative of the positive leaf
height tends uniformly to zero as the ambient direction approaches the
support plane, simultaneously at all spatial radii. -/
theorem raw_normal_original_axis_log_height_slope_tends_to_zero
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
    {ε:ℝ}(ep:0<ε):
    ∃θ:ℝ,0<θ ∧ ∀y∈A.leaf m,inner ℝ y m<θ*‖y‖ →
      ∀u∈A.tangentPlane y,‖y‖*|inner ℝ (coordinateToEuclidean u) m|≤
        (ε*inner ℝ y m)*‖coordinateToEuclidean u‖:=by
  obtain ⟨P,np,split,ker⟩:=complex_projection_normal_plane_estimates m flat.1
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let M:=IntrinsicBlowdownLeaf A m
  let X:M→E3:=IntrinsicBlowdownLeaf.position
  have emb:=A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2) hits N nc unit orth
    (fun y hy=>(side y hy).2)
  have nz(y:E3)(yl:y∈A.leaf m):y≠0:=by intro e;have h:=(side y yl).1;simp [e] at h
  have leq(y:E3)(yl:y∈A.leaf m):A.leaf y=A.leaf m:=(A.leaf_eq_or_disjoint _ _).resolve_right
    (fun h=>Set.disjoint_left.mp h (A.mem_leaf_self y) yl)
  obtain ⟨K,kp,sl⟩:=A.quadratic_decay_uniform_log_height_slope cp quad shrinks finer iso hits outside
  obtain ⟨d,c,dp,ds,cpos,disks⟩:=A.quadratic_decay_uniform_centered_gauss_disks cp quad shrinks finer iso hits outside
  obtain ⟨α,ap,compare⟩:=small_projection_patch_matches_log_chart
  let r:=min (d/2) (α/80)
  have rp:0<r:=lt_min (half_pos dp) (by positivity)
  have rd:r<d:=(min_le_left _ _).trans_lt (half_lt_self dp)
  let ξ:=min 1 (ε*c*r/4)
  have xp:0<ξ:=lt_min zero_lt_one (by positivity)
  obtain ⟨η,npη,small⟩:=raw_normal_original_axis_low_log_graph_small_height_variation s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker xp
  obtain ⟨q,qp,threshold⟩:=logarithmic_disk_global_low_threshold 1 2 K (by norm_num) kp
  let δ:=min η q
  let θ:=min (1/2:ℝ) (δ/2)
  have δp:0<δ:=lt_min npη qp
  refine ⟨θ,lt_min (by norm_num) (half_pos δp),?_⟩
  intro y yl low
  have yp:0<‖y‖:=norm_pos_iff.mpr (nz _ yl)
  have hp:= (side y yl).1
  have hl:inner ℝ y m<‖y‖/2:=by
    have h:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) yp.le)
    linarith
  have nd:‖y‖≤2*‖P y‖:=by have e:=split y;rw [abs_of_pos hp] at e;linarith
  have py:0<‖P y‖:=by linarith
  have pn:P y≠0:=norm_pos_iff.mp py
  have hδ:inner ℝ y m<δ*‖P y‖:=by
    have bound:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
    nlinarith [mul_le_mul_of_nonneg_left nd δp.le]
  have lowη:=hδ.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) py.le)
  have lowq:=hδ.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) py.le)
  obtain ⟨F,F0,fgr⟩:=small y yl lowη
  have fbd(z):inner ℝ (F z) m≤2*inner ℝ y m:=by
    have diff:= (abs_lt.mp (fgr z).2.2).2
    have h:=mul_le_mul_of_nonneg_right (show ξ≤1 from min_le_left _ _) hp.le
    linarith
  have lowF:=threshold F P (fun v=>inner ℝ v m) y lowq np (fun z=>⟨(fgr z).2.1,fbd z⟩)
  let p:M:=⟨y,yl⟩
  let f:C(closedBall (0:ℂ) 1,M):=⟨fun z=>⟨F z,(fgr z).1⟩,emb.continuous_iff.mpr F.continuous⟩
  have f0:f ⟨0,by simp⟩=p:=IntrinsicBlowdownLeaf.ext F0
  have inject(z):∃V∈𝓝 (f z),InjOn (fun v:M=>P (X v)) V:=by
    have lf:K*inner ℝ (F z) m<‖F z‖:=by
      have positive:0<K*inner ℝ (F z) m:=mul_pos kp (side _ (fgr z).1).1
      linarith [lowF z]
    apply A.leaf_projection_injective_neighborhood_of_tilt reg m P split (f z) lf
    exact sl (F z) (A.leaf_subset_regular reg (fgr z).1) (nz _ (fgr z).1) m
      (fun v hv=>(side _ (leq _ (fgr z).1 ▸ hv)).1)
  have yreg:=A.leaf_subset_regular reg yl
  obtain ⟨Q,member,chord,speed⟩:=disks y yreg (nz _ yl)
  let Y:=coordinateToEuclidean ∘ Q.position
  have center:Y 0=y:=Q.center
  have sr:ball (0:ℂ) r⊆ball 0 (1/4096):=ball_subset_ball (rd.trans ds).le
  have cr:ball (0:ℂ) r⊆closedBall 0 d:=fun _ hw=>ball_subset_closedBall (ball_subset_ball rd.le hw)
  have cy:ContinuousOn Y (ball (0:ℂ) r):=fun z hz=>coordinateToEuclidean.continuous.continuousAt.comp_continuousWithinAt
    (Q.analytic z (sr hz)).continuousAt.continuousWithinAt
  let b:C(ball (0:ℂ) r,M):=⟨fun w=>⟨Y w,leq y yl ▸ member w (cr w.2)⟩,
    emb.continuous_iff.mpr (continuousOn_iff_continuous_domRestrict.mp cy)⟩
  have same:=compare (fun v:M=>P (X v)) (P.continuous.comp emb.continuous) f p pn f0
    (fun z=>(fgr z).2.1) inject rp b (IntrinsicBlowdownLeaf.ext center) (by
      intro w
      change ‖P (Y w)/P y-1‖<α
      rw [div_sub_one pn,norm_div,div_lt_iff₀ py]
      have distbd:‖P (Y w)-P y‖≤20*‖y‖*‖(w:ℂ)‖:=by
        rw [←map_sub]
        exact (np _).trans (by simpa only [Y,comp_apply,dist_eq_norm] using chord (w:ℂ) (cr w.2))
      have ws:‖(w:ℂ)‖<α/80:= (mem_ball_zero_iff.mp w.2).trans_le (min_le_right _ _)
      calc
        _≤20*(2*‖P y‖)*‖(w:ℂ)‖:=distbd.trans (by gcongr)
        _<20*(2*‖P y‖)*(α/80):= mul_lt_mul_of_pos_left ws (by positivity)
        _≤α*‖P y‖:=by nlinarith [mul_nonneg ap.le py.le])
  let T:=innerSL ℝ m
  have action(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  let h:=T ∘ Y
  have harm:HarmonicOnNhd h (ball 0 r):=fun z hz=>((Q.harmonic z (sr hz)).comp_CLM coordinateToEuclidean).comp_CLM T
  have hh:h 0=inner ℝ y m:=by change T (Y 0)=_;rw [center,action]
  have osc(z:ℂ)(hz:z∈ball 0 r):|h z-h 0|≤ξ*inner ℝ y m:=by
    obtain ⟨t,eq⟩:=same ⟨z,hz⟩
    have phys:Y z=F t:=congrArg X eq
    rw [hh];change |T (Y z)-_|≤_;rw [phys,action];exact (fgr t).2.2.le
  intro u hu
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  rw [←A.tangentPlane_eq_of_patch yreg Q zero Q.center] at hu
  obtain ⟨w,rfl⟩:=hu
  let D:=coordinateToEuclidean.comp (fderiv ℝ Q.position 0)
  have dh:HasFDerivAt h (T.comp D) 0:=T.hasFDerivAt.comp 0
    (coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 zero).differentiableAt.hasFDerivAt)
  have raw:=harmonic_height_gradient_from_oscillation rp (mul_pos xp hp) harm osc w
  rw [dh.fderiv] at raw
  have bd:|inner ℝ (D w) m|≤(4*(ξ*inner ℝ y m)/r)*‖w‖:=by
    simpa only [ContinuousLinearMap.comp_apply,action,Real.norm_eq_abs] using raw
  have coeff:4*ξ/r≤ε*c:=(div_le_iff₀ rp).mpr (by linarith [show ξ≤ε*c*r/4 from min_le_right _ _])
  change ‖y‖*|inner ℝ (D w) m|≤(ε*inner ℝ y m)*‖D w‖
  calc
    _≤‖y‖*((4*(ξ*inner ℝ y m)/r)*‖w‖):=mul_le_mul_of_nonneg_left bd yp.le
    _=(4*ξ/r)*(‖y‖*(inner ℝ y m*‖w‖)):=by ring
    _≤(ε*c)*(‖y‖*(inner ℝ y m*‖w‖)):=mul_le_mul_of_nonneg_right coeff (by positivity)
    _=(ε*inner ℝ y m)*((c*‖y‖)*‖w‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (speed w) (mul_nonneg ep.le hp.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_log_height_slope_tends_to_zero
