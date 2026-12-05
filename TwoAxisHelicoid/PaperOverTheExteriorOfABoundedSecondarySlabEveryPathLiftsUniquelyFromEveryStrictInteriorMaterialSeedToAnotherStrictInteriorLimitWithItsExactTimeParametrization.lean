import TwoAxisHelicoid.PaperEveryExteriorChainFromAnyStrictInteriorSecondarySlabSeedEndsAtAnotherStrictInteriorLimitOnTheSameUltrafilter
import TwoAxisHelicoid.PaperMaterialSectionsThatMatchAtTheVerticesOfATimeSubdivisionGiveOneContinuousLiftOfTheEntirePrescribedParameterizedPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- Every path in the exterior lifts from every strict interior seed.
The terminal sequence again has a strict interior limit on the same
ultrafilter, and the regular lift is unique among all continuous material
lifts of the projected path sharing the initial material mark. -/
theorem all_exterior_paths_of_a_bounded_secondary_slab_lift_from_every_original_interior_seed_to_another_strict_interior_limit_with_unique_exact_material_continuation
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
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀x:E3,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) →
      ∀q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
       (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (γ 0)) →
       ∃x':E3,∃q':ℕ→s.carrier,P x'=P (γ 1) ∧ H x'∈Ioo (H lo) (H hi) ∧
        Tendsto (fun i=>Z i (q' i)) (D.l:Filter ℕ) (𝓝 x') ∧ (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q' i))=P (γ 1)) ∧
        ∀ᶠ i in (D.l:Filter ℕ),∃f:I→s.carrier,Continuous f ∧ f 0=q i ∧ f 1=q' i ∧
          (∀u,P (Z i (f u))=P (γ u) ∧ H (Z i (f u))∈Ioo (H lo) (H hi) ∧
            f u∈OriginalProjectionChartRegion (P ∘ Z i)) ∧
          ∀ g : I → s.carrier, Continuous g → g 0 = q i → (∀ u, P (Z i (g u)) = P (γ u)) → g = f := by
  intro o b Y Z S H P here lo low hi high ordered
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨r,rp,ρ,ρp,tracks⟩:=every_finite_exterior_track_from_a_strict_secondary_slab_seed_has_a_strict_interior_final_limit_on_the_same_original_ultrafilter
    D nz wh flat normal p tp tz here lo low hi high ordered
  refine ⟨8*r,by positivity,?_⟩
  intro γ cγ reg x proj band q cv ev
  let T:=fun u=>P (γ u)
  have ct:Continuous T:=P.continuous.comp cγ
  let B:=fun k:I=>T ⁻¹' ball (T k) (ρ/2)
  have op(k:I):IsOpen (B k):=isOpen_ball.preimage ct
  have cover:univ⊆⋃k,B k:=fun u _=>mem_iUnion.mpr ⟨u,mem_ball_self (half_pos ρp)⟩
  obtain ⟨t,t0,mono,⟨m,last⟩,sub⟩:=exists_monotone_Icc_subset_open_cover_unitInterval op cover
  let N:=m+1
  have nt:0<N:=Nat.zero_lt_succ _
  have atN:t N=1:=last N (Nat.le_succ _)
  have small(j:ℕ)(u:I)(hu:u∈Icc (t j) (t (j+1))):T u∈ball (T (t j)) ρ:=by
    obtain ⟨k,subset⟩:=sub j
    have a:dist (T u) (T k)<ρ/2:=subset hu
    have b:dist (T (t j)) (T k)<ρ/2:=subset (left_mem_Icc.mpr (mono (Nat.le_succ _)))
    rw [dist_comm (T (t j))] at b
    exact mem_ball.mpr ((dist_triangle _ (T k) _).trans_lt (by linarith only [a,b]))
  have p0:P (γ (t 0))=P (γ 0):=by rw [t0]
  obtain ⟨v,q',g,vp,vi,lim,ev',tracked⟩:=tracks N (fun j=>γ (t j)) (fun j _=>reg _)
    (fun j _=>small j _ (right_mem_Icc.mpr (mono (Nat.le_succ _)))) x (proj.trans p0.symm) band q cv
    (ev.mono fun _ h=>h.trans p0.symm)
  rw [atN] at vp ev'
  refine ⟨v,q',vp,vi,lim,ev',?_⟩
  filter_upwards [tracked] with i ⟨start,finish,sheets⟩
  let G:=fun j u=>g i j (T u)
  let Law:=fun u q'=>P (Z i q')=T u ∧ H (Z i q')∈Ioo (H lo) (H hi) ∧ q'∈OriginalProjectionChartRegion (P ∘ Z i)
  obtain ⟨f,cf,f0,f1,all⟩:=continuous_sections_on_finitely_many_consecutive_time_intervals_glue_to_one_lift_of_the_entire_parameterized_path t t0 mono N nt atN G Law (by
    intro j jn
    obtain ⟨⟨cg,points⟩,match'⟩:=sheets j jn
    exact ⟨cg.comp ct.continuousOn (small j),fun u hu=>points _ (small j u hu),match'⟩)
  rw [t0] at start
  rw [atN] at finish
  refine ⟨f,cf,f0.trans start,f1.trans finish,all,?_⟩
  intro g' cg start' pr
  obtain ⟨_,loc⟩:=the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there (P ∘ Z i)
  have unique:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (P ∘ Z i) loc
    (⟨f,cf⟩:C(I,s.carrier)) (⟨g',cg⟩:C(I,s.carrier)) (fun u=>(all u).2.2)
    (fun u=>(all u).1.trans (pr u).symm) 0 ((f0.trans start).trans start'.symm)
  exact funext fun u=>(unique u).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_exterior_paths_of_a_bounded_secondary_slab_lift_from_every_original_interior_seed_to_another_strict_interior_limit_with_unique_exact_material_continuation
