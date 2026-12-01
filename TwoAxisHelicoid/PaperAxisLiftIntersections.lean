import TwoAxisHelicoid.PaperTwoAxisIndependentPeriods
import TwoAxisHelicoid.PaperAxisTorusReflectionData
import TwoAxisHelicoid.TorusReflectedAxesUniqueIntersection

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function Complex
open scoped ComplexConjugate

/-- The actual two-axis lifts form a crossing grid: every lattice
translate of one actual axis lift meets every lattice translate of the
other exactly once. End asymptotics and a pre-existing two-disk cut
are not assumptions. -/
theorem paper_two_axis_lattice_lifts_cross_once (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ (γX γZ : ℝ → s.carrier) (ξX ξZ : ℝ → ℂ) (v w : ℂ),
      IsClosedEmbedding γX ∧ IsClosedEmbedding γZ ∧
      (∀ t, s.position (γX t)=![t,0,0]) ∧ (∀ t, s.position (γZ t)=![0,0,t]) ∧
      IsClosedEmbedding ξX ∧ IsClosedEmbedding ξZ ∧
      (∀ t, periodTorusProjection s.modelTorus (ξX t)=s.topologicalCompactification
        (OnePoint.map γX (onePointRealOrientationCircle.symm (t : OrientationCircle)))) ∧
      (∀ t, periodTorusProjection s.modelTorus (ξZ t)=s.topologicalCompactification
        (OnePoint.map γZ (onePointRealOrientationCircle.symm (t : OrientationCircle)))) ∧
      v∈s.modelTorus.lattice ∧ w∈s.modelTorus.lattice ∧
      (∀ t, ξX (t+1)=ξX t+v) ∧ (∀ t, ξZ (t+1)=ξZ t+w) ∧
      LinearIndependent ℝ ![v,w] ∧
      ∀ ν μ : s.modelTorus.lattice, ∃! z : ℂ,
        z∈range (fun t => ξX t+(ν : ℂ)) ∧ z∈range (fun t => ξZ t+(μ : ℂ)) := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨γX,γZ,ξX,ξZ,v,w,γXclosed,γZclosed,lineX,lineZ,ξXclosed,ξZclosed,pX,pZ,mV,mW,stepX,stepZ,independent⟩ :=
    paper_two_axes_independent_topological_periods s horizontal vertical
  let T := s.topologicalCompactification
  let H := onePointRealOrientationCircle
  let u := T ∘ OnePoint.map γX ∘ H.symm
  let v' := T ∘ OnePoint.map γZ ∘ H.symm
  let k := H.symm.trans ((Homeomorph.neg ℝ).onePointCongr.trans H)
  have embeddedU : IsEmbedding u := T.isEmbedding.comp
    ((closed_embedding_onePoint_map γXclosed).comp H.symm.isEmbedding)
  have embeddedV : IsEmbedding v' := T.isEmbedding.comp
    ((closed_embedding_onePoint_map γZclosed).comp H.symm.isEmbedding)
  obtain ⟨f,square,fixed,reverse,e,source,center,reflection⟩ :=
    paper_two_axis_torus_reflection_data s horizontal γX γZ lineX lineZ
  have onCircle : T (γX 0 : OnePoint s.carrier)∈range u := by
    refine ⟨H ((0 : ℝ) : OnePoint ℝ),?_⟩
    change T (OnePoint.map γX (H.symm (H ((0 : ℝ) : OnePoint ℝ))))=_
    rw [H.symm_apply_apply]
    rfl
  refine ⟨γX,γZ,ξX,ξZ,v,w,γXclosed,γZclosed,lineX,lineZ,ξXclosed,ξZclosed,
    pX,pZ,mV,mW,stepX,stepZ,independent,?_⟩
  intro ν μ
  let ξ := fun t => ξX t+(ν : ℂ)
  let η := fun t => ξZ t+(μ : ℂ)
  have closedξ : IsClosedEmbedding ξ := (Homeomorph.addRight (ν : ℂ)).isClosedEmbedding.comp ξXclosed
  have closedη : IsClosedEmbedding η := (Homeomorph.addRight (μ : ℂ)).isClosedEmbedding.comp ξZclosed
  have projectionξ (t : ℝ) : periodTorusProjection s.modelTorus (ξ t)=u (t : OrientationCircle) := by
    change periodTorusProjection s.modelTorus (ξX t+(ν : ℂ))=_
    rw [periodTorusProjection_add_lattice s.modelTorus _ _ ν.2]
    exact pX t
  have projectionη (t : ℝ) : periodTorusProjection s.modelTorus (η t)=v' (t : OrientationCircle) := by
    change periodTorusProjection s.modelTorus (ξZ t+(μ : ℂ))=_
    rw [periodTorusProjection_add_lattice s.modelTorus _ _ μ.2]
    exact pZ t
  have periodξ (t : ℝ) : ξ (t+1)=ξ t+v := by dsimp only [ξ]; rw [stepX]; abel
  have periodη (t : ℝ) : η (t+1)=η t+w := by dsimp only [η]; rw [stepZ]; abel
  exact reflected_torus_axes_plane_lifts_intersect_once s.modelTorus u v' embeddedU embeddedV.injective
    ξ η closedξ closedη projectionξ projectionη v w periodξ periodη independent
    f square fixed k k.injective onePoint_real_negation_circle_degree reverse
    (T (γX 0 : OnePoint s.carrier)) onCircle e source center reflection

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_lattice_lifts_cross_once
