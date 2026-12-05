import TwoAxisHelicoid.PaperTheAffineMarkedTorusCoordinateIsAnActualHolomorphicPunctureOnTheOriginalSurface
import TwoAxisHelicoid.PaperTheTwoTrueReflectionLociInTheAffineRhombicPunctureAreExactlyTheOrthogonalDiameters
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold ComplexConjugate
/-- On the same finite end of the original surface, the two actual
half-turns act exactly by conjugation and negative conjugation throughout
a neighborhood of infinity in a genuine holomorphic puncture coordinate. -/
theorem both_original_half_turns_act_by_the_two_exact_reflections_in_one_genuine_holomorphic_puncture_coordinate
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=T
    ∃(D:PuncturedComplexEnd M)(f g:M≃ₜM),D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      (∀p,WithLp.ofLp (f p:E3)=halfTurnX (WithLp.ofLp (p:E3))) ∧ (∀p,WithLp.ofLp (g p:E3)=halfTurnZ (WithLp.ofLp (p:E3))) ∧
      ∀ᶠ p in cocompact M,p∈D.coord.source ∧ f p∈D.coord.source ∧ g p∈D.coord.source ∧
        D.coord (f p)=conj (D.coord p) ∧ D.coord (g p)= -conj (D.coord p):=by
  let _:=T
  let _:=hT.1
  obtain ⟨E,hE,t,ht,J,f,g,mf,mg,hol,inv,z0,rf,rg⟩:=every_original_surface_containing_the_two_standard_lines_has_a_genuine_holomorphic_puncture_and_biholomorphic_rhombic_marking raw normal hT ax az
  let b:M:=⟨coordinateToEuclidean ![(0:ℝ),0,0],ax ⟨0,rfl⟩⟩
  obtain ⟨D,hD,proj⟩:=the_finite_surface_has_a_holomorphic_puncture_in_the_very_affine_coordinate_of_its_pointed_marking b E hE J z0 hol inv
  let L:=rhombicPeriodPair t ht
  obtain ⟨e,h0,ep⟩:=periodTorusProjection_isLocalHomeomorph L 0
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (e.open_source.mem_nhds h0)
  have src:∀ᶠ p in cocompact M,p∈D.coord.source:=by change D.coord.source∈cocompact M;simpa only [compl_compl] using D.compact_core.compl_mem_cocompact
  have good:∀ᶠ p in cocompact M,p∈D.coord.source ∧ D.coord p∈ball (0:ℂ) r:=src.and (D.to_zero.eventually (ball_mem_nhds _ rp))
  refine ⟨D,f,g,hD,mf,mg,?_⟩
  filter_upwards [good,f.isClosedEmbedding.tendsto_cocompact.eventually good,g.isClosedEmbedding.tendsto_cocompact.eventually good] with p pp ff gg
  have cj:conj (D.coord p)∈ball (0:ℂ) r:=by simpa only [mem_ball_zero_iff,norm_conj] using pp.2
  have negcj:-conj (D.coord p)∈ball (0:ℂ) r:=by simpa only [mem_ball_zero_iff,norm_neg] using cj
  refine ⟨pp.1,ff.1,gg.1,?_,?_⟩
  · apply e.injOn (sub ff.2) (sub cj)
    rw [←ep,proj _ ff.1]
    change J (f.onePointCongr (p:OnePoint M))=_
    rw [rf,←proj p pp.1,rhombicHorizontalReflection_projection]
  · apply e.injOn (sub gg.2) (sub negcj)
    rw [←ep,proj _ gg.1]
    change J (g.onePointCongr (p:OnePoint M))=_
    rw [rg,←proj p pp.1,rhombicVerticalReflection_projection]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_original_half_turns_act_by_the_two_exact_reflections_in_one_genuine_holomorphic_puncture_coordinate
