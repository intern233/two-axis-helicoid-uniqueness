import TwoAxisHelicoid.PaperRawNormalAxisPlaneCoordinates
import TwoAxisHelicoid.PaperRawSingleLeafLogDisks
import TwoAxisHelicoid.PaperConformalLeafProjectionNorm
import TwoAxisHelicoid.PaperLiftLogDiskToParameter
import TwoAxisHelicoid.PaperLogDiskHarmonicHeight

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- On an actual one-sided raw leaf normal to an original axis, under
quadratic curvature decay the whole central unit projection disk of
any sufficiently low logarithmic sheet has arbitrarily small relative
height oscillation, uniformly in its radius and angular position. -/
theorem raw_normal_original_axis_low_log_graph_small_height_variation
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
    (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) {ε:ℝ}(ep:0<ε):
    ∃η:ℝ,0<η ∧ ∀y∈A.leaf m,inner ℝ y m<η*‖P y‖ →
      ∃F:C(closedBall (0:ℂ) 1,E3),F ⟨0,by simp⟩=y ∧
        ∀z,F z∈A.leaf m ∧ P (F z)=Complex.exp z*P y ∧ |inner ℝ (F z) m-inner ℝ y m|<ε*inner ℝ y m:=by
  obtain ⟨reg,_,side,_,_,_,full,_,sc⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let _:=A.intrinsicLeafTopology reg
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have tp(q:IntrinsicBlowdownLeaf A m):0<T q.position:=by rw [act];exact (side _ q.mem_leaf).1
  obtain ⟨d,Z,dZ,geo⟩:=A.simply_connected_one_sided_leaf_has_global_disk_parameter finer reg
    (paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular) iso regular hits outside
    T (by simp [T,innerSL_apply_norm,flat.1]) tp (full (by simp)) sc
  let H:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  have eqH:H=IntrinsicBlowdownLeaf.position ∘ d:=funext fun w=>(dZ w).symm
  have embH:Topology.IsEmbedding H:=by
    rw [eqH]
    exact (A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2) hits N nc unit orth
      (fun y hy=>(side y hy).2)).comp d.isEmbedding
  have ranH:range H=A.leaf m:=by
    ext q
    constructor
    · rintro ⟨w,rfl⟩
      change Z (w:ℂ)∈A.leaf m
      rw [←dZ w]
      exact (d w).mem_leaf
    · intro hy
      obtain ⟨w,hw⟩:=d.surjective (⟨q,hy⟩:IntrinsicBlowdownLeaf A m)
      exact ⟨⟨w.1,w.2⟩,(dZ w).symm.trans (congrArg IntrinsicBlowdownLeaf.position hw)⟩
  have Zl(w:ℂ)(hw:w∈complexUnitDisk):Z w∈A.leaf m:=ranH ▸ mem_range_self (⟨w,hw⟩:complexUnitDisk)
  obtain ⟨X,embX,ranX,_,ax⟩:=raw_normal_original_axis_global_plane_coordinates s horizontal vertical finer
    shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  rw [raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical finer
    shrinks A iso blowup regular hits outside N nc unit orth m axis flat] at ranX
  obtain ⟨log,clog,explog⟩:=cut_leaf_projection_has_complex_logarithm X embX m ax P P.continuous ker
  rw [ranX] at clog explog
  obtain ⟨K,kp,sl⟩:=A.quadratic_decay_uniform_log_height_slope cp quad shrinks finer iso hits outside
  have yn(y:E3)(yl:y∈A.leaf m):y≠0:=by
    intro e;have b:=(side y yl).1;simp [e] at b
  have tilt(y:E3)(yl:y∈A.leaf m):∀u∈A.tangentPlane y,‖y‖*|inner ℝ (coordinateToEuclidean u) m|≤
      (K*inner ℝ y m)*‖coordinateToEuclidean u‖:=by
    have leq:A.leaf y=A.leaf m:=(A.leaf_eq_or_disjoint _ _).resolve_right
      (fun h=>Set.disjoint_left.mp h (A.mem_leaf_self y) yl)
    exact sl y (A.leaf_subset_regular reg yl) (yn y yl) m (fun v hv=>(side v (leq ▸ hv)).1)
  obtain ⟨R,r1,osc⟩:=large_log_disk_harmonic_height_oscillation ep
  have rp:0<R:=zero_lt_one.trans r1
  obtain ⟨B,δ,b1,dp,get⟩:=A.quadratic_decay_single_leaf_covers_large_log_disks cp quad shrinks finer iso hits outside
    (fun y hy=>regular y hy.2) N nc unit orth reg (fun y hy=>(side y hy).2) m P np split (fun y hy=>(side y hy).1) R rp
  obtain ⟨q,qp,qbd⟩:=logarithmic_disk_global_low_threshold R B K (zero_lt_one.trans_le b1) kp
  refine ⟨min q δ,lt_min qp dp,?_⟩
  intro y yl low
  have lowq:=lt_of_lt_of_le low (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have lowd:=lt_of_lt_of_le low (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  obtain ⟨F,Fo,gr⟩:=get y yl lowd
  have pn:P y≠0:=by intro n;rw [n,norm_zero,mul_zero] at low;exact lt_asymm low (side y yl).1
  have innerlow:=qbd F P (fun w=>inner ℝ w m) y lowq np (fun z=>⟨(gr z).2.1,(gr z).2.2.2⟩)
  have nproj(z):P (F z)≠0:=(gr z).2.1 ▸ mul_ne_zero (Complex.exp_ne_zero _) pn
  let D:={v:E3|v∈A.leaf m ∧ P v≠0}
  have inverse:=log_section_exact_continuous_inverse (D:=D) log clog P (fun v hv=>explog v hv.1 hv.2)
    rp F (fun z=>⟨(gr z).1,nproj z⟩) (fun z=>by rw [Fo];exact (gr z).2.1)
  have finj:Injective F:=by
    intro u v e;have same:=congrArg log e;rw [inverse u,inverse v] at same;exact Subtype.ext (add_right_cancel same)
  obtain ⟨G,cg,gim,ginj,GZ⟩:=lift_log_disk_into_conformal_parameter F Z embH
    (fun z=>ranH ▸ (gr z).1) finj
  have zeroG:Z (G 0)=y:=(GZ ⟨0,mem_closedBall_self rp.le⟩).trans Fo
  have graph:=osc (P ∘ Z) G (T ∘ Z) (P y) pn (fun z hz=>(geo z hz).1.comp_CLM T)
    (fun z hz=>by change 0<T (Z z);rw [act];exact (side _ (Zl z hz)).1)
    (gim.mono_left ball_subset_closedBall) (ginj.mono ball_subset_closedBall)
    (fun z hz=>by
      have hz':=ball_subset_closedBall hz
      have lz:Z (G z)∈A.leaf m:=Zl _ (gim hz')
      have ll:2*K*inner ℝ (Z (G z)) m≤‖Z (G z)‖:=by
        rw [GZ ⟨z,hz'⟩];exact innerlow ⟨z,hz'⟩
      exact ⟨(cg z hz').continuousAt (closedBall_mem_nhds_of_mem hz),
        conformal_disk_projection_singular_bounds finer A regular reg Z m P np split Zl geo tilt (gim hz') (yn _ lz) ll⟩)
    (fun z hz=>by change P (Z (G z))=_;rw [GZ ⟨z,ball_subset_closedBall hz⟩];exact (gr _).2.1)
  let J:closedBall (0:ℂ) 1→closedBall (0:ℂ) R:=Set.inclusion (closedBall_subset_closedBall r1.le)
  let F':C(closedBall (0:ℂ) 1,E3):=⟨F ∘ J,F.continuous.comp (continuous_inclusion _)⟩
  refine ⟨F',Fo,fun z=>⟨(gr (J z)).1,(gr (J z)).2.1,?_⟩⟩
  have h:=graph (z:ℂ) z.2
  change |T (Z (G z))-T (Z (G 0))|<ε*T (Z (G 0)) at h
  rw [zeroG,show Z (G (z:ℂ))=F (J z) from GZ (J z),act,act] at h
  exact h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_low_log_graph_small_height_variation
