import TwoAxisHelicoid.PaperAxisTorusReflectionChart
import TwoAxisHelicoid.CompactifiedAxisReflection
import TwoAxisHelicoid.TorusReflectionPrimitiveCircle

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function Complex
open scoped ComplexConjugate

/-- Every actual lifted period of the complete straight axis is primitive
in the topological torus lattice. In particular no asymptotic, curvature,
conformal compactification, or previously computed homology class is input. -/
theorem paper_horizontal_axis_period_primitive (s : PaperSurface)
    (axis : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (γ : ℝ → s.carrier) (closed : IsClosedEmbedding γ)
    (line : ∀ t, s.position (γ t)=![t,0,0])
    (ξ : ℝ → ℂ) (closedLift : IsClosedEmbedding ξ)
    (projection : ∀ t, periodTorusProjection s.modelTorus (ξ t)=
      s.topologicalCompactification (OnePoint.map γ
        (onePointRealOrientationCircle.symm (t : OrientationCircle))))
    (ω : ℂ) (member : ω∈s.modelTorus.lattice) (nonzero : ω≠0)
    (period : ∀ t, ξ (t+1)=ξ t+ω) :
    ∀ k : ℤ, ∀ ν∈s.modelTorus.lattice, ω=(k : ℝ) • ν → k=1 ∨ k= -1 := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨f,involutive,move,fixed,_⟩ := paper_axis_has_swapped_local_sides s axis
  have fixedLine (p : s.carrier) : f p=p ↔ p∈range γ := by
    constructor
    · intro hp
      obtain ⟨one,two⟩ := (fixed p).mp hp
      refine ⟨s.position p 0,s.closedEmbedding.injective ?_⟩
      rw [line]
      ext j
      fin_cases j <;> simp [one,two]
    · rintro ⟨t,rfl⟩
      apply (fixed _).mpr
      rw [line]
      exact ⟨rfl,rfl⟩
  let T := s.topologicalCompactification
  let u := T ∘ OnePoint.map γ ∘ onePointRealOrientationCircle.symm
  have embedded : IsEmbedding u := T.isEmbedding.comp
    ((closed_embedding_onePoint_map closed).comp onePointRealOrientationCircle.symm.isEmbedding)
  let F := T.symm.trans (f.onePointCongr.trans T)
  obtain ⟨square,fixedCircle⟩ := onePoint_conjugated_axis_reflection T f involutive γ fixedLine
  obtain ⟨e,source,center,reflection⟩ := paper_axis_torus_reflection_chart s axis f move (γ 0) 0 (line 0)
  have present : T (γ 0 : OnePoint s.carrier)∈range u := by
    refine ⟨onePointRealOrientationCircle ((0 : ℝ) : OnePoint ℝ),?_⟩
    change T (OnePoint.map γ (onePointRealOrientationCircle.symm
      (onePointRealOrientationCircle ((0 : ℝ) : OnePoint ℝ)) ))=T (γ 0 : OnePoint s.carrier)
    rw [Homeomorph.symm_apply_apply]
    rfl
  obtain ⟨G,_,lift,fixedLift⟩ := torus_reflection_circle_has_unique_fixed_plane_line
    s.modelTorus u embedded ξ closedLift projection F square fixedCircle
    (T (γ 0 : OnePoint s.carrier)) present e source center reflection
  obtain ⟨A,action⟩ := continuous_torus_lift_has_linear_period_action s.modelTorus s.modelTorus
    F G G.continuous lift
  have invariant : A ω=ω := by
    have eigen := torus_circle_equivariance_period_eigenvector s.modelTorus F G G.continuous lift
      A action u ξ closedLift.continuous projection ω member period id 1
      orientationCircle_degree_id (fun c => (fixedCircle _).mpr (mem_range_self c))
    simpa only [Int.cast_one,one_smul] using eigen
  exact reflection_axis_period_primitive s.modelTorus G A action u embedded.injective ξ projection
    ω nonzero period fixedLift invariant

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_horizontal_axis_period_primitive
