import TwoAxisHelicoid.PaperOriginalMarksAtOneFixedProjectionAndInUniformStrictHeightBandsHaveATrueSameUltrafilterInteriorLimit
import TwoAxisHelicoid.PaperFiniteContinuationOfPrescribedMaterialSectionsAtASingleFilterKeepsEverySharedVertexOnTheSameOriginalSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- Finite polygonal paths in the exterior of the puncture can be tracked
on the same original material through prescribed initial marks. This
gives equality at chart junctions, also for a closed projected itinerary. -/
theorem finite_chains_on_either_secondary_face_lift_through_prescribed_original_marks_with_exact_material_matching_inside_the_arbitrarily_thin_strict_slab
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
    ∀v:E3,v=lo ∨ v=hi → ∀r>0,∃ρ>0,∀N:ℕ,∀ε>0,∃η>0,∀y:ℕ→E3,
      (∀j≤N,H (y j)=H v ∧ 8*r<dist (P v) (P (y j))) →
      (∀j<N,dist (P (y (j+1))) (P (y j))<ρ) →
      ∀x:E3,P x=P (y 0) → H x∈Ioo (H lo) (H hi) → |H x-H v|<η →
      ∀q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
       (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (y 0)) →
        ∃g:ℕ→ℕ→ℂ→s.carrier,∀ᶠ i in (D.l:Filter ℕ),g i 0 (P (y 0))=q i ∧ ∀j<N,
          (ContinuousOn (g i j) (ball (P (y j)) ρ) ∧ ∀z∈ball (P (y j)) ρ,
            P (Z i (g i j z))=z ∧ H (Z i (g i j z))∈Ioo (H lo) (H hi) ∧ |H (Z i (g i j z))-H v|<ε) ∧
          g i j (P (y (j+1)))=g i (j+1) (P (y (j+1))) := by
  classical
  intro o b Y Z S H P here lo low hi high v face r rp
  obtain ⟨ρ,ρp,extend⟩:=any_prescribed_original_interior_mark_near_either_secondary_singular_face_extends_on_its_same_sheet_over_one_uniform_projection_disk_in_the_exterior
    D nz wh flat normal p tp tz here lo low hi high v face r rp
  let A:={y:E3|H y=H v ∧ 8*r<dist (P v) (P y)}
  let Seed:=fun (y:E3)(η:ℝ)(q:ℕ→s.carrier)=>∃x:E3,P x=P y ∧ H x∈Ioo (H lo) (H hi) ∧ |H x-H v|<η ∧
    Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) ∧ (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P y)
  let Good:=fun (i:ℕ)(y:E3)(ε:ℝ)(g:ℂ→s.carrier)=>ContinuousOn g (ball (P y) ρ) ∧ ∀z∈ball (P y) ρ,
    P (Z i (g z))=z ∧ H (Z i (g z))∈Ioo (H lo) (H hi) ∧ |H (Z i (g z))-H v|<ε
  have widen(y:E3){c d:ℝ}(le:c≤d)(q:ℕ→s.carrier)(h:Seed y c q):Seed y d q:=by
    obtain ⟨x,pr,bnd,cl,lim,ev⟩:=h
    exact ⟨x,pr,bnd,cl.trans_le le,lim,ev⟩
  have relax(i:ℕ)(y:E3){c d:ℝ}(le:c≤d)(g:ℂ→s.carrier)(h:Good i y c g):Good i y d g:=
    ⟨h.1,fun z hz=>⟨(h.2 z hz).1,(h.2 z hz).2.1,(h.2 z hz).2.2.trans_le le⟩⟩
  have one(ε:ℝ)(ep:0<ε):∃η>0,∀y∈A,∀w∈A,dist (P w) (P y)<ρ→∀q,Seed y η q →
      ∃q':ℕ→s.carrier,∃g:ℕ→ℂ→s.carrier,Seed w ε q' ∧ (∀ᶠ i in (D.l:Filter ℕ),g i (P y)=q i ∧ g i (P w)=q' i ∧ Good i y ε (g i)):=by
    obtain ⟨η,ηp,localg⟩:=extend (ε/2) (half_pos ep)
    refine ⟨η,ηp,?_⟩
    intro y ys w _ near q qs
    obtain ⟨x,pr,bnd,cl,lim,ev⟩:=qs
    obtain ⟨a₀,ap,graphs⟩:=localg y ys.1 ys.2 x pr bnd cl q lim ev
    let g:=fun i=>if chosen:∃u:ℂ→s.carrier,ContinuousOn u (ball (P y) ρ) ∧ u (P y)=q i ∧ ∀z∈ball (P y) ρ,
        P (Z i (u z))=z ∧ H (Z i (u z))∈Ioo (H lo+a₀) (H hi-a₀) ∧ |H (Z i (u z))-H v|<ε/2 then chosen.choose else fun _=>q i
    let q':=fun i=>g i (P w)
    have valid:∀ᶠ i in (D.l:Filter ℕ),ContinuousOn (g i) (ball (P y) ρ) ∧ g i (P y)=q i ∧ ∀z∈ball (P y) ρ,
        P (Z i (g i z))=z ∧ H (Z i (g i z))∈Ioo (H lo+a₀) (H hi-a₀) ∧ |H (Z i (g i z))-H v|<ε/2:=by
      filter_upwards [graphs] with i chosen
      dsimp only [g]
      rw [dite_eq_left chosen]
      exact chosen.choose_spec
    have endrow:=valid.mono (fun i h=>h.2.2 (P w) (mem_ball.mpr near))
    obtain ⟨v',epj,inside,thin,tends⟩:=original_marks_in_one_exact_projected_fiber_and_a_uniform_strict_height_band_have_a_same_filter_strict_interior_limit D.l (fun i=>Z i (q' i)) flat.1 ap endrow
    refine ⟨q',g,⟨v',epj,inside,thin.trans_lt (half_lt_self ep),tends,endrow.mono fun _ h=>h.1⟩,?_⟩
    filter_upwards [valid] with i ⟨cg,start,law⟩
    refine ⟨start,rfl,cg,?_⟩
    intro z hz
    obtain ⟨proj,band,height⟩:=law z hz
    exact ⟨proj,by constructor <;> linarith only [band.1,band.2,ap],height.trans (half_lt_self ep)⟩
  refine ⟨ρ,ρp,?_⟩
  intro N ε ep
  obtain ⟨η,ηp,chain⟩:=finite_continuation_of_prescribed_original_sections_glues_at_every_material_vertex (D.l:Filter ℕ) A P ρ Seed Good widen relax one N ε ep
  exact ⟨η,ηp,fun y ys near x pr bnd thin q cv ev=>chain y ys near q ⟨x,pr,bnd,thin,cv,ev⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_chains_on_either_secondary_face_lift_through_prescribed_original_marks_with_exact_material_matching_inside_the_arbitrarily_thin_strict_slab
