import TwoAxisHelicoid.PaperCompactifiedSchwarz
import TwoAxisHelicoid.ProperLineCompactification

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000

theorem paper_horizontal_reflection_connected {M : Set E3} [LocallyCompactSpace M]
    (horizontal : x1Axis⊆M) (f : M ≃ₜ M)
    (move : ∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) :
    IsPreconnected {q : OnePoint M | f.onePointCongr q=q} := by
  let C:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let F : M → Fin 3 → ℝ:=fun x=>WithLp.ofLp (x:E3)
  have emb : IsEmbedding F := C.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  have vne : (![1,0,0] : Fin 3→ℝ)≠0 := by
    intro h
    have e:=congrFun h 0
    norm_num at e
  obtain ⟨γ,cl,act⟩ := embedded_straight_line_parameter emb 0 ![1,0,0] vne (fun r=>by
    have h : (![r,0,0] : Fin 3→ℝ)∈range F := ⟨⟨coordinateToEuclidean ![r,0,0],horizontal ⟨r,rfl⟩⟩,rfl⟩
    simpa using h)
  have action (r : ℝ) : F (γ r)=![r,0,0] := by simpa using act r
  have fixed (v : Fin 3→ℝ) : halfTurnX v=v ↔ v∈range (fun r : ℝ => (![r,0,0] : Fin 3→ℝ)) := by
    exact halfTurnX_fixed_iff v
  rw [compactified_line_fixed_locus emb γ (fun r=>![r,0,0]) action halfTurnX fixed f move]
  exact isPreconnected_range (closed_embedding_onePoint_map cl).continuous

theorem paper_physical_reflections_distinct {M : Set E3}
    (horizontal : x1Axis⊆M) (f g : M ≃ₜ M)
    (moveF : ∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3)))
    (moveG : ∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) :
    (f.onePointCongr:OnePoint M→OnePoint M)≠g.onePointCongr := by
  intro eq
  let x : M:=⟨coordinateToEuclidean ![1,0,0],horizontal ⟨1,rfl⟩⟩
  have fg : f x=g x := OnePoint.coe_eq_coe.mp (congrFun eq (x:OnePoint M))
  have e:=congrArg (fun y : M=>WithLp.ofLp (y:E3)) fg
  rw [moveF,moveG] at e
  have first:=congrFun e 0
  norm_num [x,halfTurnX,halfTurnZ] at first

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_horizontal_reflection_connected
#print axioms TwoAxisHelicoid.Paper.paper_physical_reflections_distinct
