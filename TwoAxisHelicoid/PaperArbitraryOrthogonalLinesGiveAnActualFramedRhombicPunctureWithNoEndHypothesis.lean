import TwoAxisHelicoid.PaperTwoActualStraightAxesSupplyTheOriginalPunctureAndTheFullRhombicMarkingWithoutEndAssumptions
import TwoAxisHelicoid.PaperStandardAxesFrame
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Starting with the exact two-geometric-lines assumption of Theorem 1.2,
a genuine rigid frame gives the holomorphic punctured chart and the rhombic
compactification with both physical half turns. The surface supplies its own
normal and its own complex structure. -/
theorem the_original_orthogonal_lines_hypothesis_supplies_a_framed_holomorphic_puncture_and_actual_rhombic_marking
    (s:PaperSurface)(lines:ContainsOrthogonalLines s.image):
    ∃F:HelicoidSpatialFrame,let M:=(s.transport F).image
    x1Axis⊆M ∧ x3Axis⊆M ∧ ∃(N:E3→E3)(S:ChartedSpace ℂ M),
    IsGeometricUnitNormalField M N ∧ IsComplexStructureOf M N S ∧
    letI:=S
    ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
    letI:=compactifiedEndAtlas E
    ∃(t:ℝ)(ht:0<t)(J:OnePoint M≃ₜPeriodTorus (rhombicPeriodPair t ht))(f g:M≃ₜM),
      (∀x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm ∧
      J OnePoint.infty=0 ∧ (∀x,J (f.onePointCongr x)=rhombicHorizontalReflection ht (J x)) ∧
      (∀x,J (g.onePointCongr x)=rhombicVerticalReflection ht (J x)):=by
  obtain ⟨_,_,v,w,⟨vn,a,rfl⟩,⟨wn,b,rfl⟩,orth,lv,lw⟩:=lines
  have coords(o d:E3)(sub:(range fun t:ℝ=>o+t • d)⊆s.image)(t:ℝ):
      WithLp.ofLp o+t • WithLp.ofLp d∈range s.position:=by
    obtain ⟨q,hq⟩:=sub ⟨t,rfl⟩
    exact ⟨q,congrArg WithLp.ofLp hq⟩
  obtain ⟨F,hx,hz⟩:=s.orthogonal_lines_coordinate_frame (WithLp.ofLp a) (WithLp.ofLp b)
    (WithLp.ofLp v) (WithLp.ofLp w) (ofLp_ne_zero vn) (ofLp_ne_zero wn) (by rwa [←inner_eq_dot]) (coords _ _ lv) (coords _ _ lw)
  let M:=(s.transport F).image
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s.transport F,rfl⟩
  have ax:x1Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=hx t
    exact ⟨q,congrArg coordinateToEuclidean eq⟩
  have az:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=hz t
    exact ⟨q,congrArg coordinateToEuclidean eq⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal hm
  obtain ⟨S,hS⟩:=geometric_unit_normal_has_induced_atlas hm normal
  exact ⟨F,ax,az,N,S,normal,hS,every_original_surface_containing_the_two_standard_lines_has_a_genuine_holomorphic_puncture_and_biholomorphic_rhombic_marking hm normal hS ax az⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_orthogonal_lines_hypothesis_supplies_a_framed_holomorphic_puncture_and_actual_rhombic_marking
