import TwoAxisHelicoid.PaperEveryRegularPointOfEveryAffineFlatFaceOfAnActualUnmarkedRawEndHasUniformExactLeafProjectionChartsWithConjugateErrorProportionalToSeedHeightExcess
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralRegularFaceLifts
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace Manifold ContDiff
theorem near_each_regular_affine_face_point_every_sufficiently_low_positive_leaf_seed_has_a_uniform_projection_chart_with_two_sided_height_excess_control
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}{h₀:ℝ}(flat:IsFlatBlowdownPlane D.atlas n h₀){w:E3}(regular:w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
    ∃η ρ δ:ℝ,0<η ∧ 0<ρ ∧ 0<δ ∧ ∀y∈D.L\D.P,dist y w<η→0<H y→H y<δ→
      ∃G:C(ball (P y) ρ,E3),(∀z,P y=z.val→G z=y) ∧
        ∀z,G z∈D.atlas.leaf y ∧ P (G z)=z.val ∧ H y/2≤H (G z) ∧ H (G z)≤2*H y:=by
  intro P H
  obtain ⟨η,R,m,B,ep,rp,rsmall,mp,_,charts⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks D.finer D.atlas regular (D.regular w regular) D.hits D.outside
  let ρ:=m*(R/256)/2
  let δ:=m*R/128
  have posρ:0<ρ:=by dsimp [ρ];positivity
  have posδ:0<δ:=by dsimp [δ];positivity
  refine ⟨η,ρ,δ,ep,posρ,posδ,?_⟩
  intro y yr near hp low
  obtain ⟨Q,_,leaf,chords,_⟩:=charts y yr.1 near
  let X:=fun u:ℂ=>coordinateToEuclidean (Q.position u)
  have x0:X 0=y:=Q.center
  have positive:∀v∈D.atlas.leaf y,0<H v:=by
    have yp:h₀ < inner ℝ y n:=by
      rw [real_inner_comm]
      exact sub_pos.mp hp
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yp.ne').resolve_right (fun bad=>yp.asymm (bad y (D.atlas.mem_leaf_self _)))
    intro v hv
    change 0 < inner ℝ n v-h₀
    rw [real_inner_comm]
    exact sub_pos.mpr (all _ hv)
  have dom:closedBall (0:ℂ) R⊆ball 0 (1/4096):=closedBall_subset_ball rsmall
  have ct:ContinuousOn X (closedBall 0 R):=(coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono dom
  have harmonic:HarmonicOnNhd (fun u=>H (X u)) (ball 0 R):=fun z hz=>((Q.harmonic z (dom (ball_subset_closedBall hz))).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)).sub (harmonicAt_const h₀)
  have small:64*H (X 0)/R≤ m/2:=by
    rw [x0]
    apply (div_le_iff₀ rp).mpr
    change H y< m*R/128 at low
    linarith only [low]
  obtain ⟨T,t0,properties⟩:=a_uniformly_chord_bounded_minimal_disk_admits_an_exact_projected_section_with_two_sided_excess_control_above_any_affine_face X h₀ flat.1 rp mp ct (fun u hu v hv=>(chords u hu v hv).1) harmonic (fun u hu=>positive _ (leaf u (ball_subset_closedBall hu))) small
  let V:=ball (P y) ρ
  let k(z:V):ball (P (X 0)) ρ:=⟨z.val,by rw [x0];exact z.property⟩
  have kc:Continuous k:=Continuous.subtype_mk continuous_subtype_val _
  have sub:closedBall (0:ℂ) (R/256)⊆closedBall 0 R:=closedBall_subset_closedBall (by linarith)
  let G:C(V,E3):=⟨fun z=>X (T (k z)),ct.comp_continuous (T.continuous.comp kc) (fun z=>sub (properties (k z)).1)⟩
  refine ⟨G,?_,?_⟩
  · intro z eq
    have ke:k z=⟨P (X 0),mem_ball_self posρ⟩:=Subtype.ext (eq.symm.trans (congrArg P x0.symm))
    change X (T (k z))=y
    rw [ke,t0,x0]
  · intro z
    obtain ⟨inDisk,inj,lo,hi⟩:=properties (k z)
    exact ⟨leaf _ (sub inDisk),inj,(congrArg (fun v=>H v/2) x0.symm).le.trans lo,hi.trans_eq (congrArg (fun v=>2*H v) x0)⟩

theorem a_compact_regular_affine_face_window_has_one_common_horizontal_graph_radius_with_two_sided_multiplicative_height_excess_control
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}{h₀:ℝ}(flat:IsFlatBlowdownPlane D.atlas n h₀){K:Set E3}(compact:IsCompact K)(regular:∀w∈K,w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
    ∃r>0,∀w∈K,∀y∈D.L\D.P,dist y w<r→0<H y→H y<r→
      ∃G:C(ball (P y) r,E3),(∀z,P y=z.val→G z=y) ∧
        ∀z,G z∈D.atlas.leaf y ∧ P (G z)=z.val ∧ H y/2≤H (G z) ∧ H (G z)≤2*H y:=by
  classical
  intro P H
  by_cases non:K.Nonempty
  · choose η ρ δ ep rp dp localGraph using fun w:K=>D.near_each_regular_affine_face_point_every_sufficiently_low_positive_leaf_seed_has_a_uniform_projection_chart_with_two_sided_height_excess_control flat (regular w w.property)
    let U(w:K):=ball w.val (η w/2)
    obtain ⟨F,cover⟩:=compact.elim_finite_subcover U (fun _=>isOpen_ball) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (ep _))⟩)
    obtain ⟨w,hw⟩:=non
    obtain ⟨v,vF,_⟩:=mem_iUnion₂.mp (cover hw)
    have fne:F.Nonempty:=⟨v,vF⟩
    let amount(z:K):=min (η z/2) (min (ρ z) (δ z))
    let r:=F.inf' fne amount
    have good:0<r:=(Finset.lt_inf'_iff fne).mpr (fun z _=>lt_min (half_pos (ep _)) (lt_min (rp _) (dp _)))
    refine ⟨r,good,?_⟩
    intro x xK y yr near pos low
    obtain ⟨z,zF,xnear⟩:=mem_iUnion₂.mp (cover xK)
    have small:r≤amount z:=Finset.inf'_le _ zF
    have sr:r≤η z/2:=small.trans (min_le_left _ _)
    have sρ:r≤ρ z:=small.trans ((min_le_right _ _).trans (min_le_left _ _))
    have sδ:r≤δ z:=small.trans ((min_le_right _ _).trans (min_le_right _ _))
    have actual:dist y z.val<η z:=by
      change dist x z.val<η z/2 at xnear
      linarith only [dist_triangle y x z.val,near,sr,xnear]
    obtain ⟨G,center,law⟩:=localGraph z y yr actual pos (low.trans_le sδ)
    let k(t:ball (P y) r):ball (P y) (ρ z):=⟨t.val,ball_subset_ball sρ t.property⟩
    refine ⟨⟨fun t=>G (k t),G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,fun t e=>center (k t) e,fun t=>law (k t)⟩
  · exact ⟨1,zero_lt_one,fun w hw=>(non ⟨w,hw⟩).elim⟩

theorem on_each_compact_regular_affine_face_window_projection_is_locally_injective_on_the_whole_original_limit_support_at_every_sufficiently_shallow_nonflat_mark
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}{h₀:ℝ}(central:IsFlatBlowdownPlane D.atlas n 0)(flat:IsFlatBlowdownPlane D.atlas n h₀){K:Set E3}(compact:IsCompact K)(regular:∀w∈K,w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
    ∃r>0,∀w∈K,∀y∈D.L\D.P,dist y w<r→0<H y→H y<r→¬IsFlatBlowdownPlane D.atlas n (inner ℝ n y)→
      ∃U∈𝓝 y,InjOn P (U∩D.L):=by
  intro P H
  obtain ⟨r,rp,graph⟩:=D.a_compact_regular_affine_face_window_has_one_common_horizontal_graph_radius_with_two_sided_multiplicative_height_excess_control flat compact regular
  refine ⟨r,rp,?_⟩
  intro w wK y yr near yp low gap
  obtain ⟨G,g0,law⟩:=graph w wK y yr near yp low
  let A:=D.atlas
  let M:=IntrinsicBlowdownLeaf A y
  let _:=A.intrinsicLeafTopology yr
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have ng:¬IsFlatBlowdownPlane A n (inner ℝ y n):=by rwa [←real_inner_comm y n]
  obtain ⟨single,_,⟨F⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks A D.singular D.regular D.hits D.outside N nc nu no central yr ng
  have emb:=A.single_leaf_position_isEmbedding D.finer yr (fun z hz=>D.regular z hz.2) D.hits N nc nu no single
  let V:=ball (0:ℂ) r
  let tr(z:V):ball (P y) r:=⟨z.val+P y,by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using (show z.val∈ball (0:ℂ) r from z.property)⟩
  have tc:Continuous tr:=(continuous_subtype_val.add_const (P y)).subtype_mk _
  let g(z:V):M:=⟨G (tr z),(law (tr z)).1⟩
  have gc:Continuous g:=emb.continuous_iff.mpr (G.continuous.comp tc)
  have gi:Injective g:=by
    intro u v eq
    have p:=congrArg (fun q:M=>P (X q)) eq
    change P (G (tr u))=P (G (tr v)) at p
    rw [(law _).2.1,(law _).2.1] at p
    exact Subtype.ext (add_right_cancel p)
  let e:V≃ₜℂ:=(cm1OpenDiskHomeomorphUnitBall rp).trans cm1BallHomeomorphComplex
  let f:=F.symm ∘ g ∘ e.symm
  have fOpen:=a_continuous_injection_of_the_complex_plane_is_an_open_embedding f (F.symm.continuous.comp (gc.comp e.symm.continuous)) (F.symm.injective.comp (gi.comp e.symm.injective))
  have rearrange:g=F ∘ f ∘ e:=by funext t;simp [f]
  have og:IsOpenEmbedding g:=rearrange ▸ F.isOpenEmbedding.comp (fOpen.comp e.isOpenEmbedding)
  let seed:M:=⟨y,A.mem_leaf_self _⟩
  have sm:seed∈range g:=by
    let zero:V:=⟨0,mem_ball_self rp⟩
    exact ⟨zero,emb.injective (g0 (tr zero) (by change P y=0+P y;simp))⟩
  have nb:range g∈𝓝 seed:=og.isOpen_range.mem_nhds sm
  rw [emb.isInducing.nhds_eq_comap] at nb
  obtain ⟨W,wn,sub⟩:=Filter.mem_comap.mp nb
  have repel:y∉closure (D.L\A.leaf y):=fun acc=>single y (A.mem_leaf_self y) (accumulating_leaves_force_actual_double_normal_sheets D.finer A yr (D.regular y yr.2) D.hits N nc nu no acc)
  let U:=W∩(closure (D.L\A.leaf y))ᶜ
  refine ⟨U,inter_mem wn (isClosed_closure.isOpen_compl.mem_nhds repel),?_⟩
  have lift(v:E3)(hv:v∈U∩D.L):∃t:V,G (tr t)=v:=by
    have own:v∈A.leaf y:=by
      by_contra out
      exact hv.1.2 (subset_closure ⟨hv.2,out⟩)
    let q:M:=⟨v,own⟩
    obtain ⟨t,inside⟩:=sub (show X q∈W from hv.1.1)
    exact ⟨t,congrArg X inside⟩
  intro i hi j hj eq
  obtain ⟨u,rfl⟩:=lift i hi
  obtain ⟨v,rfl⟩:=lift j hj
  rw [(law _).2.1,(law _).2.1] at eq
  exact congrArg G (Subtype.ext eq)
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.near_each_regular_affine_face_point_every_sufficiently_low_positive_leaf_seed_has_a_uniform_projection_chart_with_two_sided_height_excess_control
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.a_compact_regular_affine_face_window_has_one_common_horizontal_graph_radius_with_two_sided_multiplicative_height_excess_control
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.on_each_compact_regular_affine_face_window_projection_is_locally_injective_on_the_whole_original_limit_support_at_every_sufficiently_shallow_nonflat_mark
