import TwoAxisHelicoid.PaperEveryStrictInteriorSeedOfASecondarySlabExtendsOnTheSameOriginalMaterialThroughAUniformProjectionDiskThroughoutTheExteriorBeyondAUniversalMultipleOfItsFullThickness
import TwoAxisHelicoid.PaperFiniteChainsAroundAPuncturedSecondarySingularFaceAreTrackedOnTheSameOriginalMaterialInArbitrarilyThinStrictInteriorBands
import TwoAxisHelicoid.PaperOnEveryCompactStarShapedPatchOfFlatMaterialSeedWindowsTheUniformlyLowOriginalProjectionGraphCanBeChosenToPassThroughTheExactPrescribedMovingMaterialMark
import TwoAxisHelicoid.PaperAChainOfPrescribedMaterialSectionsTerminatesAtASecondAdmissibleSeedOnTheSameUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
theorem every_finite_exterior_track_from_a_strict_secondary_slab_seed_has_a_strict_interior_final_limit_on_the_same_original_ultrafilter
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
    ∃r>0,∃ρ>0,∀N:ℕ,∀y:ℕ→E3,
      (∀j≤N,H (y j)=H lo ∧ 8*r<dist (P lo) (P (y j))) →
      (∀j<N,dist (P (y (j+1))) (P (y j))<ρ) →
      ∀x:E3,P x=P (y 0) → H x∈Ioo (H lo) (H hi) →
      ∀q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
       (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (y 0)) →
        ∃u:E3,∃q':ℕ→s.carrier,∃g:ℕ→ℕ→ℂ→s.carrier,P u=P (y N) ∧ H u∈Ioo (H lo) (H hi) ∧
          Tendsto (fun i=>Z i (q' i)) (D.l:Filter ℕ) (𝓝 u) ∧ (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q' i))=P (y N)) ∧
          ∀ᶠ i in (D.l:Filter ℕ),g i 0 (P (y 0))=q i ∧ g i N (P (y N))=q' i ∧ ∀j<N,
          (ContinuousOn (g i j) (ball (P (y j)) ρ) ∧ ∀z∈ball (P (y j)) ρ,
            P (Z i (g i j z))=z ∧ H (Z i (g i j z))∈Ioo (H lo) (H hi) ∧
            g i j z∈OriginalProjectionChartRegion (P ∘ Z i)) ∧
          g i j (P (y (j+1)))=g i (j+1) (P (y (j+1))) := by
  classical
  intro o b Y Z S H P here lo low hi high ordered
  obtain ⟨r,rp,ρ,ρp,extend⟩:=all_strict_interior_material_seeds_of_a_secondary_slab_have_same_sheet_uniform_projected_disks_at_every_exterior_position_sufficiently_far_relative_to_the_full_slab_width
    D nz wh flat normal p tp tz here lo low hi high ordered
  let A:={y:E3|H y=H lo ∧ 8*r<dist (P lo) (P y)}
  let Seed:=fun (y:E3)(_η:ℝ)(q:ℕ→s.carrier)=>∃x:E3,P x=P y ∧ H x∈Ioo (H lo) (H hi) ∧
    Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) ∧ (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P y)
  let Good:=fun (i:ℕ)(y:E3)(_ε:ℝ)(g:ℂ→s.carrier)=>ContinuousOn g (ball (P y) ρ) ∧ ∀z∈ball (P y) ρ,
    P (Z i (g z))=z ∧ H (Z i (g z))∈Ioo (H lo) (H hi) ∧ g z∈OriginalProjectionChartRegion (P ∘ Z i)
  have one(ε:ℝ)(_ep:0<ε):∃η>0,∀y∈A,∀w∈A,dist (P w) (P y)<ρ→∀q,Seed y η q →
      ∃q':ℕ→s.carrier,∃g:ℕ→ℂ→s.carrier,Seed w ε q' ∧ (∀ᶠ i in (D.l:Filter ℕ),g i (P y)=q i ∧ g i (P w)=q' i ∧ Good i y ε (g i)):=by
    refine ⟨1,zero_lt_one,?_⟩
    intro y ys w _ near q qs
    obtain ⟨x,pr,bnd,lim,ev⟩:=qs
    obtain ⟨a₀,ap,graphs⟩:=extend y ys.1 ys.2 x pr bnd q lim ev
    let L:=fun i (u:ℂ→s.carrier)=>ContinuousOn u (ball (P y) ρ) ∧ u (P y)=q i ∧ ∀z∈ball (P y) ρ,
        P (Z i (u z))=z ∧ H (Z i (u z))∈Ioo (H lo+a₀) (H hi-a₀)
    let g:=fun i=>if chosen:∃u,L i u then chosen.choose else fun _=>q i
    let q':=fun i=>g i (P w)
    have valid:∀ᶠ i in (D.l:Filter ℕ),L i (g i):=by
      filter_upwards [graphs] with i chosen
      change ∃u,L i u at chosen
      dsimp only [g]
      rw [dite_eq_left chosen]
      exact chosen.choose_spec
    let W:=H hi-H lo+1
    have endrow:∀ᶠ i in (D.l:Filter ℕ),P (Z i (q' i))=P w ∧ H (Z i (q' i))∈Ioo (H lo+a₀) (H hi-a₀) ∧ |H (Z i (q' i))-H lo|<W:=by
      filter_upwards [valid] with i hv
      obtain ⟨proj,band⟩:=hv.2.2 (P w) (mem_ball.mpr near)
      change H (Z i (q' i))∈Ioo (H lo+a₀) (H hi-a₀) at band
      refine ⟨proj,band,?_⟩
      rw [abs_of_pos (by linarith only [band.1,ap])]
      dsimp only [W];linarith only [band.2,ap]
    obtain ⟨u,epj,inside,_,tends⟩:=original_marks_in_one_exact_projected_fiber_and_a_uniform_strict_height_band_have_a_same_filter_strict_interior_limit D.l (fun i=>Z i (q' i)) flat.1 ap endrow
    refine ⟨q',g,⟨u,epj,inside,tends,endrow.mono fun _ h=>h.1⟩,?_⟩
    filter_upwards [valid] with i ⟨cg,start,law⟩
    refine ⟨start,rfl,cg,?_⟩
    intro z hz
    obtain ⟨proj,band⟩:=law z hz
    exact ⟨proj,by constructor <;> linarith only [band.1,band.2,ap],an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region
      (P ∘ Z i) isOpen_ball (g i) cg (fun z hz=>(law z hz).1) hz⟩
  refine ⟨r,rp,ρ,ρp,?_⟩
  intro N y ys near x pr bnd q lim ev
  obtain ⟨η,_,chain⟩:=finite_continuation_of_prescribed_original_sections_keeps_an_admissible_final_seed_and_glues_at_every_material_vertex (D.l:Filter ℕ) A P ρ Seed Good
    (by intro y a b ab q h;exact h) (by intro i y a b ab g h;exact h) one N 1 zero_lt_one
  obtain ⟨q',g,⟨u,proj,band,cv,finalp⟩,graphs⟩:=chain y ys near q ⟨x,pr,bnd,lim,ev⟩
  exact ⟨u,q',g,proj,band,cv,finalp,graphs⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_finite_exterior_track_from_a_strict_secondary_slab_seed_has_a_strict_interior_final_limit_on_the_same_original_ultrafilter
