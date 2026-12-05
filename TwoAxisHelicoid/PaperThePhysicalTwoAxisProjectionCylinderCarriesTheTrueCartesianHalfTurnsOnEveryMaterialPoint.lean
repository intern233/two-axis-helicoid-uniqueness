import TwoAxisHelicoid.PaperEveryExteriorOfTheActualProperTwoAxisProjectionIsConnectedEvenAtCriticalCylinders
import TwoAxisHelicoid.PaperRawThirdAxisPairedDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology Manifold RealInnerProductSpace ContDiff Matrix ComplexConjugate
/-- The original cylinder section is acted on by the real physical half-turns,
including their genuine pointwise Cartesian actions. -/
theorem every_physical_two_axis_projection_cylinder_carries_the_actual_coordinate_half_turns
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)(r:ℝ):
    let T:={p:s.carrier // ‖physicalTwoAxisPlaneProjection s p‖=r}
    ∃F R:T≃ₜT,Involutive F ∧ Involutive R ∧
      (∀q,s.position (F q).1=halfTurnX (s.position q.1)) ∧
      (∀q,s.position (R q).1=halfTurnY (s.position q.1)) ∧
      ∀q,s.position (F (R q)).1=halfTurnZ (s.position q.1):=by
  intro T
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S,man,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ : ChartedSpace ℂ s.carrier:=S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω s.carrier:=man
  obtain ⟨f,_,_,fm⟩:=horizontal_schwarz_on_original_surface s.closedEmbedding charts horizontal
  obtain ⟨g,_,_,gm⟩:=vertical_schwarz_on_original_surface s.closedEmbedding charts vertical
  let h:=g.trans f
  have hm(p:s.carrier):s.position (h p)=halfTurnY (s.position p):=by
    change s.position (f (g p))=_
    rw [fm,gm];ext i;fin_cases i <;> simp [halfTurnX,halfTurnZ,halfTurnY]
  let P:=physicalTwoAxisPlaneProjection s
  have pf(p:s.carrier):P (f p)=conj (P p):=by
    apply Complex.ext
    · change s.position (f p) 0=_;rw [fm];rfl
    · change s.position (f p) 2=_;rw [fm];rfl
  have ph(p:s.carrier):P (h p)= -(P p):=by
    apply Complex.ext
    · change s.position (h p) 0=_;rw [hm];rfl
    · change s.position (h p) 2=_;rw [hm];rfl
  let F:T≃ₜT:=f.subtype (fun p=>by change ‖P p‖=r ↔ ‖P (f p)‖=r;rw [pf,norm_conj])
  let R:T≃ₜT:=h.subtype (fun p=>by change ‖P p‖=r ↔ ‖P (h p)‖=r;rw [ph,norm_neg])
  have ef(q:T):s.position (F q).1=halfTurnX (s.position q.1):=fm _
  have er(q:T):s.position (R q).1=halfTurnY (s.position q.1):=hm _
  refine ⟨F,R,?_,?_,ef,er,?_⟩
  · intro q;apply Subtype.ext;apply s.closedEmbedding.injective
    rw [ef,ef];ext i;fin_cases i <;> simp [halfTurnX]
  · intro q;apply Subtype.ext;apply s.closedEmbedding.injective
    rw [er,er];ext i;fin_cases i <;> simp [halfTurnY]
  · intro q;rw [ef,er];ext i;fin_cases i <;> simp [halfTurnX,halfTurnY,halfTurnZ]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_physical_two_axis_projection_cylinder_carries_the_actual_coordinate_half_turns
