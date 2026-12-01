import TwoAxisHelicoid.ProperLineCompactification
import TwoAxisHelicoid.PaperTwoAxesNormalization
import TwoAxisHelicoid.OriginalSurfaceSchwarz

/-!
# The actual two axis circles in the topological compactification

Schwarz reflection is proved on the induced isothermal surface, then extended
only topologically to the one-point compactification. No conformal atlas at
infinity, asymptotic end, or curvature bound is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Function
open scoped ContDiff Manifold

private theorem halfTurnX_fixed_axis (x : Fin 3 → ℝ) :
    halfTurnX x=x ↔ x∈range (fun t : ℝ => (![t,0,0] : Fin 3 → ℝ)) := by
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have z1 : x 1=0 := by
      change -x 1=x 1 at h1
      linarith
    have z2 : x 2=0 := by
      change -x 2=x 2 at h2
      linarith
    exact ⟨x 0,by ext j; fin_cases j <;> simp [z1,z2]⟩
  · rintro ⟨t,rfl⟩
    ext j
    fin_cases j <;> simp [halfTurnX]

private theorem halfTurnZ_fixed_axis (x : Fin 3 → ℝ) :
    halfTurnZ x=x ↔ x∈range (fun t : ℝ => (![0,0,t] : Fin 3 → ℝ)) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have z0 : x 0=0 := by
      change -x 0=x 0 at h0
      linarith
    have z1 : x 1=0 := by
      change -x 1=x 1 at h1
      linarith
    exact ⟨x 2,by ext j; fin_cases j <;> simp [z0,z1]⟩
  · rintro ⟨t,rfl⟩
    ext j
    fin_cases j <;> simp [halfTurnZ]

/-- Actual coordinate axes compactify to embedded circles. The extended
half-turns fix exactly those circles; their common fixed set consists of the
actual origin and the actual added point. Each half-turn reverses the other
axis parameter, and the two actions commute. -/
theorem paper_coordinate_axes_compactification (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ (o : s.carrier) (γX γZ : ℝ → s.carrier) (f g : s.carrier ≃ₜ s.carrier),
      s.position o=0 ∧
      IsClosedEmbedding γX ∧ IsClosedEmbedding γZ ∧
      (∀ t, s.position (γX t)=![t,0,0]) ∧
      (∀ t, s.position (γZ t)=![0,0,t]) ∧
      IsEmbedding (OnePoint.map γX) ∧ IsEmbedding (OnePoint.map γZ) ∧
      Involutive f ∧ Involutive g ∧
      (∀ p, s.position (f p)=halfTurnX (s.position p)) ∧
      (∀ p, s.position (g p)=halfTurnZ (s.position p)) ∧
      (∀ p, f (g p)=g (f p)) ∧
      (∀ t, f (γZ t)=γZ (-t)) ∧ (∀ t, g (γX t)=γX (-t)) ∧
      {p : OnePoint s.carrier | f.onePointCongr p=p}=range (OnePoint.map γX) ∧
      {p : OnePoint s.carrier | g.onePointCongr p=p}=range (OnePoint.map γZ) ∧
      ∀ p : OnePoint s.carrier,
        (f.onePointCongr p=p ∧ g.onePointCongr p=p) ↔
          p=(o : OnePoint s.carrier) ∨ p=OnePoint.infty := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  have xne : (![1,0,0] : Fin 3 → ℝ)≠0 := by
    intro h
    have e := congrFun h 0
    norm_num at e
  have zne : (![0,0,1] : Fin 3 → ℝ)≠0 := by
    intro h
    have e := congrFun h 2
    norm_num at e
  obtain ⟨γX,clX,eX⟩ := embedded_straight_line_parameter s.closedEmbedding.isEmbedding
    0 ![1,0,0] xne (fun t => by simpa using horizontal t)
  obtain ⟨γZ,clZ,eZ⟩ := embedded_straight_line_parameter s.closedEmbedding.isEmbedding
    0 ![0,0,1] zne (fun t => by simpa using vertical t)
  have eqX (t : ℝ) : s.position (γX t)=![t,0,0] := by simpa using eX t
  have eqZ (t : ℝ) : s.position (γZ t)=![0,0,t] := by simpa using eZ t
  let o := γX 0
  have origin : s.position o=0 := by
    change s.position (γX 0)=0
    rw [eqX]
    ext j
    fin_cases j <;> rfl
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S,man,charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let : ChartedSpace ℂ s.carrier := S
  let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := man
  obtain ⟨f,_,fi,fmove⟩ := horizontal_schwarz_on_original_surface s.closedEmbedding charts horizontal
  obtain ⟨g,_,gi,gmove⟩ := vertical_schwarz_on_original_surface s.closedEmbedding charts vertical
  have fixedF := compactified_line_fixed_locus s.closedEmbedding.isEmbedding γX
    (fun t => (![t,0,0] : Fin 3 → ℝ)) eqX halfTurnX halfTurnX_fixed_axis f fmove
  have fixedG := compactified_line_fixed_locus s.closedEmbedding.isEmbedding γZ
    (fun t => (![0,0,t] : Fin 3 → ℝ)) eqZ halfTurnZ halfTurnZ_fixed_axis g gmove
  refine ⟨o,γX,γZ,f,g,origin,clX,clZ,eqX,eqZ,
    closed_embedding_onePoint_map clX,closed_embedding_onePoint_map clZ,fi,gi,
    fmove,gmove,?_,?_,?_,fixedF,fixedG,?_⟩
  · intro p
    apply s.closedEmbedding.injective
    rw [fmove,gmove,gmove,fmove]
    ext j
    fin_cases j <;> simp [halfTurnX,halfTurnZ]
  · intro t
    apply s.closedEmbedding.injective
    rw [fmove,eqZ,eqZ]
    ext j
    fin_cases j <;> simp [halfTurnX]
  · intro t
    apply s.closedEmbedding.injective
    rw [gmove,eqX,eqX]
    ext j
    fin_cases j <;> simp [halfTurnZ]
  · intro p
    induction p using OnePoint.rec with
    | infty => simp
    | coe p =>
      constructor
      · rintro ⟨hf,hg⟩
        have hf0 : f p=p := OnePoint.coe_eq_coe.mp hf
        have hg0 : g p=p := OnePoint.coe_eq_coe.mp hg
        obtain ⟨a,ha⟩ := (halfTurnX_fixed_axis _).mp
          ((fmove p).symm.trans (congrArg s.position hf0))
        obtain ⟨b,hb⟩ := (halfTurnZ_fixed_axis _).mp
          ((gmove p).symm.trans (congrArg s.position hg0))
        have zero : s.position p=0 := by
          have e := congrFun (ha.trans hb.symm) 0
          have az : a=0 := by simpa using e
          rw [← ha,az]
          ext j
          fin_cases j <;> rfl
        exact Or.inl (congrArg (OnePoint.some : s.carrier → OnePoint s.carrier)
          (s.closedEmbedding.injective (zero.trans origin.symm)))
      · rintro (h|h)
        · have po : p=o := OnePoint.coe_eq_coe.mp h
          subst p
          have ff : f o=o := s.closedEmbedding.injective (by
            rw [fmove,origin]; ext j; fin_cases j <;> simp [halfTurnX])
          have gg : g o=o := s.closedEmbedding.injective (by
            rw [gmove,origin]; ext j; fin_cases j <;> simp [halfTurnZ])
          exact ⟨congrArg (OnePoint.some : s.carrier → OnePoint s.carrier) ff,
            congrArg (OnePoint.some : s.carrier → OnePoint s.carrier) gg⟩
        · simp at h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_coordinate_axes_compactification
