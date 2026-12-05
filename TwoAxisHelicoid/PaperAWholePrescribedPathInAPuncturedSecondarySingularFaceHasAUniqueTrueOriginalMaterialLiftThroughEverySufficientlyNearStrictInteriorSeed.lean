import TwoAxisHelicoid.PaperFiniteChainsAroundAPuncturedSecondarySingularFaceAreTrackedOnTheSameOriginalMaterialInArbitrarilyThinStrictInteriorBands
import TwoAxisHelicoid.PaperMaterialSectionsThatMatchAtTheVerticesOfATimeSubdivisionGiveOneContinuousLiftOfTheEntirePrescribedParameterizedPath
import TwoAxisHelicoid.PaperOnEveryCompactStarShapedPatchOfFlatMaterialSeedWindowsTheUniformlyLowOriginalProjectionGraphCanBeChosenToPassThroughTheExactPrescribedMovingMaterialMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- Every specified continuous path in a punctured face lifts on the
original material with its exact time parametrization. The starting
point is the prescribed original mark and the entire lift remains inside
the strict slab within the requested distance of the face. -/
theorem the_entire_prescribed_path_in_a_punctured_secondary_face_has_a_regular_original_lift_in_the_strict_slab_unique_among_all_continuous_lifts_through_its_seed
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
    ∀v:E3,v=lo ∨ v=hi → ∀γ:I→E3,Continuous γ →
      (∀u,H (γ u)=H v ∧ γ u≠v) → ∀ε>0,∃η>0,∀x:E3,
      P x=P (γ 0) → H x∈Ioo (H lo) (H hi) → |H x-H v|<η →
      ∀q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
       (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (γ 0)) →
        ∀ᶠ i in (D.l:Filter ℕ),∃f:I→s.carrier,Continuous f ∧ f 0=q i ∧
          (∀u,P (Z i (f u))=P (γ u) ∧ H (Z i (f u))∈Ioo (H lo) (H hi) ∧ |H (Z i (f u))-H v|<ε ∧
            f u∈OriginalProjectionChartRegion (P ∘ Z i)) ∧
          ∀ g : I → s.carrier, Continuous g → g 0 = q i → (∀ u, P (Z i (g u)) = P (γ u)) → g = f := by
  intro o b Y Z S H P here lo low hi high v face γ cγ reg ε ep
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let T:=fun u=>P (γ u)
  have ct:Continuous T:=P.continuous.comp cγ
  have nzdist(u:I):0<dist (P v) (T u):=by
    apply dist_pos.mpr
    intro eq
    exact (reg u).2 (plane_projection_and_height_separate_points flat.1 eq.symm (by
      rw [real_inner_comm n (γ u),real_inner_comm n v]
      exact (reg u).1))
  obtain ⟨u₀,_,least⟩:=isCompact_univ.exists_isMinOn (univ_nonempty: (univ:Set I).Nonempty)
    ((continuous_const.dist ct).continuousOn)
  let r:=dist (P v) (T u₀)/16
  have rp:0<r:=div_pos (nzdist _) (by norm_num)
  have ext(u:I):8*r<dist (P v) (T u):=by
    have bnd:dist (P v) (T u₀)≤dist (P v) (T u):=least (mem_univ u)
    dsimp only [r]
    linarith only [bnd,nzdist u₀]
  obtain ⟨ρ,ρp,tracks⟩:=finite_chains_on_either_secondary_face_lift_through_prescribed_original_marks_with_exact_material_matching_inside_the_arbitrarily_thin_strict_slab
    D nz wh flat normal p tp tz here lo low hi high v face r rp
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
  obtain ⟨η,ηp,chain⟩:=tracks N ε ep
  refine ⟨η,ηp,?_⟩
  intro x proj band thin q cv ev
  have p0:P (γ (t 0))=P (γ 0):=by rw [t0]
  obtain ⟨g,tracked⟩:=chain (fun j=>γ (t j)) (fun j _=>⟨(reg _).1,ext _⟩)
    (fun j _=>small j _ (right_mem_Icc.mpr (mono (Nat.le_succ _)))) x (proj.trans p0.symm) band thin q cv
    (ev.mono fun _ h=>h.trans p0.symm)
  filter_upwards [tracked] with i ⟨start,sheets⟩
  let G:=fun j u=>g i j (T u)
  let Law:=fun u q'=>P (Z i q')=T u ∧ H (Z i q')∈Ioo (H lo) (H hi) ∧ |H (Z i q')-H v|<ε ∧ q'∈OriginalProjectionChartRegion (P ∘ Z i)
  obtain ⟨f,cf,f0,_,all⟩:=continuous_sections_on_finitely_many_consecutive_time_intervals_glue_to_one_lift_of_the_entire_parameterized_path t t0 mono N nt atN G Law (by
    intro j jn
    obtain ⟨⟨cg,points⟩,match'⟩:=sheets j jn
    refine ⟨cg.comp ct.continuousOn (small j),?_,match'⟩
    intro u hu
    have inside:=small j u hu
    obtain ⟨proj,height,near⟩:=points _ inside
    exact ⟨proj,height,near,an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region
      (P ∘ Z i) isOpen_ball (g i j) cg (fun z hz=>(points z hz).1) inside⟩)
  rw [t0] at start
  refine ⟨f,cf,f0.trans start,all,?_⟩
  intro g' cg start' pr
  obtain ⟨_,loc⟩:=the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there (P ∘ Z i)
  have unique:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (P ∘ Z i) loc
    (⟨f,cf⟩:C(I,s.carrier)) (⟨g',cg⟩:C(I,s.carrier)) (fun u=>(all u).2.2.2)
    (fun u=>(all u).1.trans (pr u).symm) 0 ((f0.trans start).trans start'.symm)
  exact funext fun u=>(unique u).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_prescribed_path_in_a_punctured_secondary_face_has_a_regular_original_lift_in_the_strict_slab_unique_among_all_continuous_lifts_through_its_seed
