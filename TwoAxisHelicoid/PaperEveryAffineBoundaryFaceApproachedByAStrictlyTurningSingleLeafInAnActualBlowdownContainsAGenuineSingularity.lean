import TwoAxisHelicoid.PaperEveryCompactRegularSetHasUniformTransverseGraphSectionsForAnyOneSidedAffineLeafHeight
import TwoAxisHelicoid.PaperUniformLowSectionsAcrossAFullCompactProjectedDiskForceAClosingTurnOnAnyLogarithmicSheetApproachingItsFace
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- If a single leaf stays strictly above an affine plane, its outward
logarithmic sheet fails to close every turn and accumulates on that plane,
then the plane contains a genuine singularity at controlled spatial radius. -/
theorem every_finite_plane_face_approached_by_a_turning_one_sided_actual_leaf_contains_a_genuine_singularity_of_that_atlas
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {y m:E3}(yr:y∈L \ S)(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)
    (split:∀u,‖u‖≤‖P u‖+|inner ℝ u m|)(c:ℝ)
    (side:∀z∈A.leaf y,c< inner ℝ z m)
    (single:∀z∈A.leaf y,¬HasDoubleNormalSheets s N a l S L z)
    (G:C({z:ℂ|0≤z.re},E3))(leaf:∀z,G z∈A.leaf y)
    {b:ℂ}(proj:∀z,P (G z)=Complex.exp z.val*b)(turn:∀z,G (exteriorLogarithmicPositiveTurn z)≠G z)
    {w:E3}(acc:w∈closure (range G))(face:inner ℝ w m=c):
    ∃p∈S,inner ℝ p m=c ∧ ‖p‖≤‖P w‖+|c|+4 := by
  by_contra! absent
  let M:=IntrinsicBlowdownLeaf A y
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  have emb:=A.single_leaf_position_isEmbedding finer yr (fun z hz=>regular z hz.2) hits N nc unit orth single
  let T:=innerSL ℝ m
  have act(z:E3):T z=inner ℝ z m:=real_inner_comm z m
  let h(z:E3):ℝ:=T z-c
  have hc:Continuous h:=T.continuous.sub continuous_const
  have pos(z:E3)(zy:z∈A.leaf y):0<h z:=sub_pos.mpr (by rw [act];exact side z zy)
  let R:=‖P w‖+1
  let K:=({p:E3|T p=c}∩closedBall (0:E3) (‖P w‖+|c|+4))
  have kc:IsCompact K:=(isCompact_closedBall _ _).inter_left (isClosed_eq T.continuous continuous_const)
  have kn:w∈K:=⟨(act w).trans face,by
    rw [mem_closedBall,dist_zero_right];have sw:=split w;rw [face] at sw;linarith⟩
  have dis:Disjoint K S:=disjoint_left.mpr fun x kx sx=>(absent x sx ((act x).symm.trans kx.1)).not_ge
    (by simpa only [mem_closedBall,dist_zero_right] using kx.2)
  obtain ⟨Ω,omegaOpen,cover,ρ,d,rp,dp,sections⟩:=A.compact_low_affine_one_sided_leaf_uniform_transverse_planar_sections finer kc ⟨w,kn⟩ dis regular hits outside
  obtain ⟨a₀,ap,tube⟩:=kc.exists_thickening_subset_open omegaOpen cover
  let δ:=min d (min 1 a₀)
  have δp:0<δ:=lt_min dp (lt_min one_pos ap)
  let p:M→ℂ:=P ∘ X
  let H:M→ℝ:=h ∘ X
  let V:Set M:={q|X q∈Ω ∧ H q<δ}
  have op:IsOpen V:=(omegaOpen.preimage emb.continuous).inter (isOpen_lt (hc.comp emb.continuous) continuous_const)
  have eqleaf(q:M):A.leaf (X q)=A.leaf y:=by
    rcases A.leaf_eq_or_disjoint (X q) y with ok|no
    · exact ok
    · exact False.elim (disjoint_left.mp no (A.mem_leaf_self _) q.mem_leaf)
  have kernel(q:M)(qU:q∈V):∀v∈A.tangentPlane (X q),P (coordinateToEuclidean v)=0 → v=0:=by
    exact (sections _ ⟨A.leaf_subset_regular yr q.mem_leaf,qU.1⟩ P T c (fun z=>by rw [act];exact split z)
      (fun z hz=>pos z (eqleaf q ▸ hz)) (qU.2.trans_le (min_le_left _ _))).1
  have loc:IsLocalHomeomorphOn p V:=A.intrinsic_transverse_projection_locally_homeomorphic yr P V (fun q hq=>kernel q hq)
  have good(q:M)(qb:‖p q‖≤R)(low:H q<δ):q∈V:=by
    refine ⟨?_,low⟩
    let z:=X q
    let t:=h z
    let foot:=z-t • m
    have tp:0<t:=pos _ q.mem_leaf
    have ts:t<1:=low.trans_le ((min_le_left _ _).trans' (min_le_right d _))
    have ta:t<a₀:=low.trans_le ((min_le_right (1:ℝ) a₀).trans' (min_le_right d _))
    have ht:T m=1:=by rw [act,real_inner_self_eq_norm_sq,mu];norm_num
    have fe:T foot=c:=by dsimp [foot,t,h];rw [map_sub,map_smul,ht];simp
    have distance:dist z foot=t:=by
      dsimp [foot];rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg tp.le,mu,mul_one]
    have nu:‖z‖≤R+|c|+1:=by
      have height:inner ℝ z m=t+c:=by dsimp [t,h];rw [act];ring
      have sp:=split z;rw [height] at sp
      have sum:=abs_add_le t c
      rw [abs_of_pos tp] at sum
      have pr:‖P z‖≤R:=qb
      linarith
    have fu:‖foot‖≤‖P w‖+|c|+4:=by
      have tri:=norm_sub_le z (t • m)
      rw [norm_smul,Real.norm_of_nonneg tp.le,mu,mul_one] at tri
      change ‖z-t • m‖≤_
      dsimp [R] at nu
      linarith
    exact tube (Metric.mem_thickening_iff.mpr ⟨foot,⟨fe,by simpa only [mem_closedBall,dist_zero_right] using fu⟩,distance ▸ ta⟩)
  have charts(q:M)(qb:‖p q‖≤R)(small:H q<δ):∃f:C(ball (p q) ρ,M),
      (∀b:ball (p q) ρ,(b:ℂ)=p q → f b=q) ∧ ∀b,p (f b)=b ∧ H (f b)≤8*H q:=by
    obtain ⟨_,f,cf,at0,values⟩:=sections _ ⟨A.leaf_subset_regular yr q.mem_leaf,(good q qb small).1⟩ P T c
      (fun z=>by rw [act];exact split z) (fun z hz=>pos z (eqleaf q ▸ hz)) (small.trans_le (min_le_left _ _))
    let g(v:ball (p q) ρ):M:=⟨f v,eqleaf q ▸ (values v).1⟩
    exact ⟨⟨g,emb.continuous_iff.mpr cf⟩,fun v ev=>IntrinsicBlowdownLeaf.ext (at0 v ev),fun v=>(values v).2⟩
  let g:C({z:ℂ|0≤z.re},M):=⟨fun z=>⟨G z,leaf z⟩,emb.continuous_iff.mpr G.continuous⟩
  have near(ε:ℝ)(ep:0<ε):∃z,‖p (g z)‖≤R ∧ H (g z)<ε:=by
    have radius:‖P w‖<R:=by dsimp [R];linarith
    have hw:h w=0:=by dsimp [h];rw [act,face,sub_self]
    have test:({q:E3|‖P q‖<R ∧ h q<ε}:Set E3)∈𝓝 w:=
      ((isOpen_lt P.continuous.norm continuous_const).inter (isOpen_lt hc continuous_const)).mem_nhds ⟨radius,show h w<ε from hw ▸ ep⟩
    obtain ⟨z,hz,⟨i,rfl⟩⟩:=mem_closure_iff_nhds.mp acc _ test
    exact ⟨i,hz.1.le,hz.2⟩
  obtain ⟨z,eq⟩:=a_whole_outward_logarithmic_sheet_approaching_the_face_of_a_uniformly_regular_projected_disk_has_a_closing_turn p H (fun q=>pos _ q.mem_leaf) op loc rp δp good charts g proj near
  exact turn z (congrArg X eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_finite_plane_face_approached_by_a_turning_one_sided_actual_leaf_contains_a_genuine_singularity_of_that_atlas
