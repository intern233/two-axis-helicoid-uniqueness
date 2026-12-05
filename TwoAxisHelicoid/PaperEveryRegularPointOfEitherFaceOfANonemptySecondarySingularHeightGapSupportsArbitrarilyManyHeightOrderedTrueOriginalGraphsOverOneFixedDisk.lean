import TwoAxisHelicoid.PaperOnBothPuncturedFacesOfEveryNonemptySecondarySingularHeightGapTheOriginalSurfacesHaveWholeProjectedDisksInArbitrarilyThinStrictInteriorHeightBands
import TwoAxisHelicoid.PaperUniformlyArbitrarilyThinOneSidedMaterialSectionsOverTheSameOpenSetSupplyArbitrarilyManySimultaneousStrictlyHeightSeparatedEntireOriginalGraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- Arbitrarily many distinct original material sheets coexist strictly in the
slab near each regular face point with uniform vertical separation, order and
a common projection disk fixed before both the tolerance and the count. -/
theorem both_faces_of_a_nonempty_secondary_gap_have_arbitrarily_many_vertically_ordered_original_sections_over_the_same_fixed_disk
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
      let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
      (∀z∈S,H z∉Ioo (H lo) (H hi)) → K.Nonempty →
      ∀v:E3,v=lo ∨ v=hi → ∀y:E3,H y=H v → y≠v → ∃ρ>0,∀N:ℕ,∀ε>0,∃a₀>0,∀ᶠ i in (D.l:Filter ℕ),
        ∃g:ℕ→ℂ→s.carrier,(∀j<N,ContinuousOn (g j) (ball (P y) ρ) ∧
          ∀z∈ball (P y) ρ,P (Z i (g j z))=z ∧ H (Z i (g j z))∈Ioo (H lo) (H hi) ∧
            a₀≤|H (Z i (g j z))-H v| ∧ |H (Z i (g j z))-H v|<ε) ∧
          ∀j<N,∀k<N,j<k→∀u∈ball (P y) ρ,∀z∈ball (P y) ρ,
            |H (Z i (g k z))-H v|+a₀≤|H (Z i (g j u))-H v| := by
  intro o b Y Z S H P L here lo low hi high K gap ne v face y yh yne
  obtain ⟨ρ,ρp,one⟩:=both_faces_of_a_nonempty_secondary_singular_height_gap_have_whole_original_projected_disks_in_arbitrarily_thin_strict_interior_bands_uniformly_separated_from_both_faces
    D nz wh flat normal p tp tz here lo low hi high gap ne v face y yh yne
  let B:=ball (P y) ρ
  let ok:=fun (i:ℕ)(g:ℂ→s.carrier)=>ContinuousOn g B ∧ ∀z∈B,
    P (Z i (g z))=z ∧ H (Z i (g z))∈Ioo (H lo) (H hi)
  let h:=fun (i:ℕ)(g:ℂ→s.carrier)(z:ℂ)=>|H (Z i (g z))-H v|
  refine ⟨ρ,ρp,?_⟩
  intro N ε ep
  obtain ⟨c,cp,all⟩:=arbitrarily_thin_sections_with_a_positive_interior_margin_give_arbitrarily_many_uniformly_separated_simultaneous_sections
    (D.l:Filter ℕ) B ok h (by
      intro η ηp
      obtain ⟨a,ap,sections⟩:=one η ηp
      refine ⟨a,ap,?_⟩
      filter_upwards [sections] with i ⟨g,cg,law⟩
      refine ⟨g,⟨cg,?_⟩,?_⟩
      · intro z hz
        obtain ⟨proj,rng,_⟩:=law z hz
        exact ⟨proj,by constructor <;> linarith only [rng.1,rng.2,ap]⟩
      · intro z hz
        obtain ⟨_,rng,thin⟩:=law z hz
        refine ⟨?_,thin⟩
        change a≤|H (Z i (g z))-H v|
        rcases face with e|e
        · rw [e,abs_of_nonneg (by linarith only [rng.1,ap])]
          linarith only [rng.1]
        · rw [e,abs_of_nonpos (by linarith only [rng.2,ap])]
          linarith only [rng.2]) N ε ep
  refine ⟨c,cp,?_⟩
  filter_upwards [all] with i ⟨g,sections,sep⟩
  refine ⟨g,?_,sep⟩
  intro j hj
  exact ⟨(sections j hj).1.1,fun z hz=>⟨((sections j hj).1.2 z hz).1,((sections j hj).1.2 z hz).2,(sections j hj).2 z hz⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_faces_of_a_nonempty_secondary_gap_have_arbitrarily_many_vertically_ordered_original_sections_over_the_same_fixed_disk
