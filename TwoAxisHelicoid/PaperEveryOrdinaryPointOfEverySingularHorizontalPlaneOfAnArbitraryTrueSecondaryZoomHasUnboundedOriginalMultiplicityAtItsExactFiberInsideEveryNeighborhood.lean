import TwoAxisHelicoid.PaperEveryPointAndEverySeededPathInEveryPuncturedSecondarySingularPlaneIsTheActualSameFilterUniformLimitOfExactRegularOriginalFiberMarksAndMaterialLifts
import TwoAxisHelicoid.PaperEachDistinctCoplanarPointIsTheExactBasepointOfAOnceParametrizedClosedRoundSpatialCircleAroundTheGivenPuncture
import TwoAxisHelicoid.PaperAnyNonfixedOrderPreservingOneTurnTransportOnClassesOfOriginalMarkedSequencesThatReturnToOneLimitProducesArbitrarilyManyDistinctOrderedMaterialMarksAtThatLimit
import TwoAxisHelicoid.PaperTwoRegularOneTurnPathsOnAnEmbeddedSurfaceWithTheSameCompleteProjectionTransferStrictNormalHeightOrderBetweenTheirMaterialEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- The face is arbitrary, including an extreme or isolated singular level.
Uniformly convergent actual returns to a punctured-plane point can never
close on an original surface in the thin band, and retain height order. -/
theorem every_regular_point_of_every_secondary_singular_horizontal_plane_has_unbounded_true_ordered_original_multiplicity_on_its_own_exact_fiber_in_each_spatial_neighborhood
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀z∈S,∀x:E3,H x=H z → x≠z →
    ∀N:ℕ,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃q:ℕ→s.carrier,
      (∀j≤N,P (Z i (q j))=P x ∧ dist (Z i (q j)) x<ε) ∧
      ((∀j≤N,∀k≤N,j<k→H (Z i (q j))<H (Z i (q k))) ∨ (∀j≤N,∀k≤N,j<k→H (Z i (q k))<H (Z i (q j)))) := by
  classical
  intro o b Z S H P here z zs x xh xn N ε ep
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨r,rp,e,γ,cγ,g0,g1,shape⟩:=each_point_distinct_from_the_puncture_on_its_plane_is_the_basepoint_of_an_exact_once_projected_round_circle_about_it flat.1 z x xh xn
  obtain ⟨seeds,lifts⟩:=each_punctured_secondary_singular_plane_has_actual_exact_fiber_seeds_at_every_point_and_every_planar_path_lifts_uniformly_from_every_such_original_seed_on_the_same_filter D nz wh flat normal p tp tz here z zs
  obtain ⟨h,hp,noClose⟩:=all_original_material_lifts_of_a_full_revolution_around_a_secondary_singularity_have_distinct_endpoints_uniformly_in_a_bounded_annulus (hi:=r) s D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here zs flat.1 rfl (by simpa only [sub_self,norm_zero] using rp)
  let Good:=fun q:ℕ→s.carrier=>Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) ∧ (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P x)
  let Track:=fun (i:ℕ)(f:I→s.carrier)=>Continuous f ∧ ∀u,P (Z i (f u))=P (γ u) ∧ |H (Z i (f u))-H z|≤h ∧ f u∈OriginalProjectionChartRegion (P ∘ Z i)
  let Rel:=fun i (q u:s.carrier)=>∃f:I→s.carrier,f 0=q ∧ f 1=u ∧ Track i f
  have existsGood:∃q,Good q:=by obtain ⟨q,cv,pr⟩:=seeds x xh xn;exact ⟨q,cv,pr.mono fun _ t=>t.1⟩
  have phys(i:ℕ)(q:s.carrier):Z i q=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i):=by
    dsimp only [Z,centeredCurvatureDilation,b,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have advance(q:ℕ→s.carrier)(good:Good q):∃u,Good u ∧ (∀ᶠ i in (D.l:Filter ℕ),Rel i (q i) (u i)):=by
    obtain ⟨f,lim,ok⟩:=lifts γ cγ (fun u=>⟨(shape u).1,(shape u).2.1⟩) q (g0.symm ▸ good.1) (g0.symm ▸ good.2)
    refine ⟨fun i=>f i 1,⟨g1 ▸ lim.tendsto_at 1,ok.mono fun _ o=>(o.2.2 1).1.trans (congrArg P g1)⟩,?_⟩
    filter_upwards [ok,Metric.tendstoUniformly_iff.mp lim h hp] with i ⟨cf,start,along⟩ thin
    refine ⟨f i,start,rfl,cf,?_⟩
    intro u
    refine ⟨(along u).1,?_,(along u).2⟩
    have level:H (γ u)=H z:=(shape u).1
    rw [←level]
    change |inner ℝ n (Z i (f i u))-inner ℝ n (γ u)|≤h
    rw [←inner_sub_right]
    have bound:=abs_real_inner_le_norm n (Z i (f i u)-γ u)
    rw [flat.1,one_mul,←dist_eq_norm,dist_comm] at bound
    exact bound.trans (thin u).le
  have strict:∀ᶠ i in (D.l:Filter ℕ),∀q v,Rel i q v→H (Z i q)≠H (Z i v):=by
    filter_upwards [noClose] with i no
    intro q v ⟨f,start,finish,cf,track⟩ eq
    have non:=no r le_rfl le_rfl e f cf (fun u=>by rw [←phys];exact (track u).1.trans (shape u).2.2) (fun u=>by rw [←phys];exact (track u).2.1)
    have pr:P (Z i (f 0))=P (Z i (f 1)):=((track 0).1.trans (congrArg P (g0.trans g1.symm))).trans (track 1).1.symm
    have ii:=surfaceCartesianEquiv.symm.injective.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (div_pos (D.marks.positive i) (tp i))).injective
    apply non (ii (plane_projection_and_height_separate_points flat.1 pr ?_))
    change inner ℝ (Z i (f 0)) n=inner ℝ (Z i (f 1)) n
    rwa [real_inner_comm n (Z i (f 0)),real_inner_comm n (Z i (f 1)),start,finish]
  have ord:∀ᶠ i in (D.l:Filter ℕ),∀q q' v v',Rel i q q'→Rel i v v'→H (Z i q)<H (Z i v)→H (Z i q')<H (Z i v'):=by
    apply Eventually.of_forall
    intro i q q' v v' ⟨f,f0,f1,cf,fp⟩ ⟨g,g0,g1,cg,gp⟩ h
    have emb:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (div_pos (D.marks.positive i) (tp i))).isEmbedding
    have ordered':=material_paths_in_the_true_projection_chart_region_with_the_same_complete_projected_trace_transfer_initial_strict_normal_height_order_to_their_endpoints (Z i) emb.continuous emb.injective flat.1 f g cf cg
      (fun u=>⟨(fp u).2.2,(gp u).2.2⟩) (fun u=>(fp u).1.trans (gp u).1.symm)
    rw [←f1,←g1]
    exact ordered' (by change H (Z i (f 0))<H (Z i (g 0));rwa [f0,g0])
  obtain ⟨q,goods,rows⟩:=an_order_preserving_nonfixed_material_return_preserving_a_class_of_moving_seeds_produces_simultaneously_distinct_values_in_that_class_of_every_finite_cardinality
    (D.l:Filter ℕ) Good Rel (fun i v=>H (Z i v)) existsGood advance strict ord N
  have all:∀ᶠ i in (D.l:Filter ℕ),∀j∈Finset.range (N+1),P (Z i (q j i))=P x ∧ dist (Z i (q j i)) x<ε:=by
    apply (eventually_all_finset _).mpr
    intro j hj
    have good:=goods j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact good.2.and (Metric.tendsto_nhds.mp good.1 ε ep)
  filter_upwards [rows,all] with i ⟨_,order⟩ fit
  exact ⟨fun j=>q j i,fun j hj=>fit j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),order⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_point_of_every_secondary_singular_horizontal_plane_has_unbounded_true_ordered_original_multiplicity_on_its_own_exact_fiber_in_each_spatial_neighborhood
