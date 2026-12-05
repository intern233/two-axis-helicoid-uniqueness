import TwoAxisHelicoid.PaperPathTransportInTheExteriorOfEverySecondarySlabIsAnOrderPreservingBijectionOfTheActualStrictInteriorSpatialHeightFibers
import TwoAxisHelicoid.PaperEveryOriginalContinuousLiftWhoseSeedsApproachTheSameStrictExteriorSlabPointConvergesUniformlyToTheSameGenuineSecondarySpatialTrack
import TwoAxisHelicoid.PaperAnyNonfixedOrderPreservingOneTurnTransportOnClassesOfOriginalMarkedSequencesThatReturnToOneLimitProducesArbitrarilyManyDistinctOrderedMaterialMarksAtThatLimit
import TwoAxisHelicoid.PaperTwoRegularOneTurnPathsOnAnEmbeddedSurfaceWithTheSameCompleteProjectionTransferStrictNormalHeightOrderBetweenTheirMaterialEndpoints
import TwoAxisHelicoid.PaperInAnySecondarySlabOfFixedThicknessAllSufficientlyWideProjectedOriginalSingleTurnsEnclosingOneBoundaryPunctureHaveGenuinelyDifferentMaterialHeightsAtTheirEnds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- A closed spatial (limit) return and the nonclosed material returns
are compatible only with unbounded original multiplicity over the very
same exact fiber, arbitrarily close to that strict interior point. -/
theorem a_fixed_point_of_a_wide_secondary_slab_spatial_circle_return_has_unbounded_strictly_ordered_original_material_multiplicity_on_its_own_exact_fiber
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∃k>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀C:ℝ,0≤C → (∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      ∀c:E3,H c=H lo → ∀r:ℝ,‖P lo-P c‖<r → H hi-H lo≤k*(r-‖P lo-P c‖) →
      ∀e:OrientationCircle ≃ₜ sphere (0:ℂ) 1,(∀u,P (γ u)=P c+r • (e ((u.val:ℝ):OrientationCircle):ℂ)) →
      ∀x∈L,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) →
      (∃F:I→E3,Continuous F ∧ F 0=x ∧ F 1=x ∧ (∀u,P (F u)=P (γ u)) ∧ FollowsActualProjectedLimitDiskGerms s p b D.l P F) →
      ∀N:ℕ,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃u:ℕ→s.carrier,
        (∀j≤N,P (Z i (u j))=P x ∧ dist (Z i (u j)) x<ε) ∧
        ((∀j≤N,∀l≤N,j<l→H (Z i (u j))<H (Z i (u l))) ∨ (∀j≤N,∀l≤N,j<l→H (Z i (u l))<H (Z i (u j)))) := by
  classical
  intro o b Y Z S H P L here lo low hi high ordered
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨r₀,_,pick⟩:=all_exterior_strict_interior_secondary_material_trace_points_have_actual_original_marks_converging_on_their_own_exact_projection_fibers D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨R,Rp,make⟩:=all_exterior_paths_of_a_bounded_secondary_slab_lift_from_every_original_interior_seed_to_another_strict_interior_limit_with_unique_exact_material_continuation D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨R',_,canonical⟩:=arbitrary_actual_original_lifts_with_initial_marks_converging_to_a_strict_secondary_slab_point_converge_uniformly_to_its_unique_spatial_plaque_track D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨k,kp,exclude⟩:=one_universal_constant_excludes_material_returns_of_all_sufficiently_wide_once_projected_turns_throughout_any_secondary_slab_of_bounded_thickness
  let R₀:=max R (max R' (8*r₀))
  have r1:R≤R₀:=le_max_left _ _
  have r2:R'≤R₀:=(le_max_left _ _).trans (le_max_right _ _)
  have r3:8*r₀≤R₀:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R₀,Rp.trans_le r1,k,kp,?_⟩
  intro γ cγ ext C cp sp c ch r around enough e circle x xin xp band fixed N ε ep
  obtain ⟨F,cF,F0,F1,pF,germF⟩:=fixed
  let Good:=fun q:ℕ→s.carrier=>Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) ∧ (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P x)
  let Track:=fun (i:ℕ)(g:I→s.carrier)=>Continuous g ∧ ∀u,P (Z i (g u))=P (γ u) ∧ H (Z i (g u))∈Ioo (H lo) (H hi) ∧ g u∈OriginalProjectionChartRegion (P ∘ Z i)
  let Rel:=fun (i:ℕ)(q q':s.carrier)=>∃g:I→s.carrier,g 0=q ∧ g 1=q' ∧ Track i g
  have existsGood:∃q,Good q:=pick (γ 0) (ext 0).1 (r3.trans_lt (ext 0).2) x xin xp band
  have same:P (γ 1)=P (γ 0):=(pF 1).symm.trans ((congrArg P (F1.trans F0.symm)).trans (pF 0))
  have advance(q:ℕ→s.carrier)(good:Good q):∃q',Good q' ∧ (∀ᶠ i in (D.l:Filter ℕ),Rel i (q i) (q' i)):=by
    obtain ⟨_,q',_,_,_,pe,paths⟩:=make γ cγ (fun u=>⟨(ext u).1,r1.trans_lt (ext u).2⟩) x xp band q good.1 (good.2.mono fun _ h=>h.trans xp)
    let OK:=fun i (g:I→s.carrier)=>g 0=q i ∧ g 1=q' i ∧ Track i g
    have choosePath:∀ᶠ i in (D.l:Filter ℕ),∃g,OK i g:=by
      filter_upwards [paths] with i ⟨g,cg,start,finish,track,_⟩
      exact ⟨g,start,finish,cg,track⟩
    let f:=fun i=>if h:∃g,OK i g then h.choose else fun _=>q i
    have path:∀ᶠ i in (D.l:Filter ℕ),OK i (f i):=by
      filter_upwards [choosePath] with i h
      dsimp only [f];rw [dite_eq_left h];exact h.choose_spec
    have start:Tendsto (fun i=>Z i (f i 0)) (D.l:Filter ℕ) (𝓝 x):=good.1.congr' (path.mono fun i h=>congrArg (Z i) h.1.symm)
    obtain ⟨G,_,_,_,_,uniform,unique⟩:=canonical γ cγ (fun u=>⟨(ext u).1,r2.trans_lt (ext u).2⟩) C cp sp x xp band f start
      (path.mono fun _ h=>⟨h.2.2.1,fun u=>(h.2.2.2 u).1⟩)
    have eq:F=G:=unique F cF F0 pF germF
    have converge:Tendsto (fun i=>Z i (f i 1)) (D.l:Filter ℕ) (𝓝 x):=by
      rw [←F1,eq]
      exact Metric.tendsto_nhds.mpr fun δ dp=>(Metric.tendstoUniformly_iff.mp uniform δ dp).mono fun _ h=>(dist_comm _ _).trans_lt (h 1)
    exact ⟨q',⟨converge.congr' (path.mono fun i h=>congrArg (Z i) h.2.1),pe.mono fun _ h=>(h.trans same).trans xp.symm⟩,path.mono fun i h=>⟨f i,h⟩⟩
  have phys(i:ℕ)(q:s.carrier):Z i q=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i):=by
    dsimp only [Z,Y,centeredCurvatureDilation,b,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have strict:∀ᶠ i in (D.l:Filter ℕ),∀q v,Rel i q v→H (Z i q)≠H (Z i v):=by
    filter_upwards [exclude (hi:=r) s D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here low flat.1 ch around (H hi-H lo) enough] with i no
    intro q v ⟨f,start,finish,cf,track⟩
    have non:=no r le_rfl le_rfl e f cf (fun u=>by rw [←phys];exact (track u).1.trans (circle u)) (fun u=>by
      rw [←phys]
      change |H (Z i (f u))-H lo|≤H hi-H lo
      rw [abs_of_pos (sub_pos.mpr (track u).2.1.1)]
      exact sub_le_sub_right (track u).2.1.2.le _)
    rw [←start,←finish,phys,phys]
    exact non.2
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
#print axioms TwoAxisHelicoid.Paper.a_fixed_point_of_a_wide_secondary_slab_spatial_circle_return_has_unbounded_strictly_ordered_original_material_multiplicity_on_its_own_exact_fiber
