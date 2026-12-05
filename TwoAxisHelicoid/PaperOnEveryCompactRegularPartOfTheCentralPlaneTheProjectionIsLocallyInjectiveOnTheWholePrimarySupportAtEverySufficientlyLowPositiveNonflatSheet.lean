import TwoAxisHelicoid.PaperEveryCompactSetOfRegularPointsInAnActualFirstMergerHasOnePositiveRadiusForTwoSidedHeightControlledHorizontalSectionsOfEveryNearbyLowPositiveLeafSeed
import TwoAxisHelicoid.PaperAnArbitraryContinuousInjectiveMaterialPlaneCoordinateIsAnOpenEmbedding
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- The local graph provided by a low positive seed is open in its intrinsic plane, and the original lamination excludes all other leaves nearby. Consequently projection is locally injective even in the full spatial support. -/
theorem FirstMergerRawBlowdown.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){K:Set E3}(compact:IsCompact K)(regular:∀w∈K,w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃r>0,∀w∈K,∀y∈D.L\D.P,dist y w<r→0<H y→H y<r→¬IsFlatBlowdownPlane D.atlas n (H y)→
      ∃U∈𝓝 y,InjOn P (U∩D.L):=by
  intro P H
  obtain ⟨r,rp,graph⟩:=D.a_compact_regular_face_window_has_one_common_radius_for_all_sufficiently_low_exact_positive_leaf_graphs_with_uniform_two_sided_height_control flat compact regular
  refine ⟨r,rp,?_⟩
  intro w wK y yr near yp low gap
  obtain ⟨G,g0,law⟩:=graph w wK y yr near yp low
  let A:=D.atlas
  let M:=IntrinsicBlowdownLeaf A y
  let _:=A.intrinsicLeafTopology yr
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have ng:¬IsFlatBlowdownPlane A n (inner ℝ y n):=by rwa [←real_inner_comm y n]
  obtain ⟨single,_,⟨F⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks A D.singular D.regular D.hits D.outside N nc nu no flat yr ng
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
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed

