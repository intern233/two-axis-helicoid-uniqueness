import TwoAxisHelicoid.PaperEmbeddedCurveHomologyGenerators

/-! Bilinear and alternating extension of the genuine geometric intersection
characters to the whole singular first homology group over F2. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

abbrev SurfaceIntersectionBilin (Y : Type) [TopologicalSpace Y] :=
  geometricSingularH1 Y →ₗ[ZMod 2] geometricSingularH1 Y →ₗ[ZMod 2] ZMod 2

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinEmbeddedCirclesGenerate.ext_duals (h : spinEmbeddedCirclesGenerate Y)
    {P Q : geometricSingularH1 Y →ₗ[ZMod 2] ZMod 2} (agree : ∀ u : SpinEmbeddedCircle Y,P u.homology=Q u.homology) : P=Q := by
  ext x
  obtain ⟨I,inst,c,rep⟩ := h x
  rw [←rep,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _=>agree (c j))

theorem spinEmbeddedCirclesGenerate.unique_dual (h : spinEmbeddedCirclesGenerate Y) (x : geometricSingularH1 Y) :
    ∃! P : geometricSingularH1 Y →ₗ[ZMod 2] ZMod 2, ∀ u : SpinEmbeddedCircle Y,P u.homology=u.dual x := by
  classical
  obtain ⟨I,inst,c,rep⟩ := h x
  let P := ∑ i,(c i).dual
  have agree (u : SpinEmbeddedCircle Y) : P u.homology=u.dual x := by
    rw [←rep,map_sum]
    change (∑ i,(c i).dual) u.homology=_
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _=>(c i).dual_commute u)
  exact ⟨P,agree,fun Q hQ=>h.ext_duals (fun u=>(hQ u).trans (agree u).symm)⟩

def spinSurfaceIntersection (h : spinEmbeddedCirclesGenerate Y) : SurfaceIntersectionBilin Y where
  toFun x := (h.unique_dual x).exists.choose
  map_add' x y := h.ext_duals (fun u=>by
    rw [(h.unique_dual (x+y)).exists.choose_spec u,LinearMap.add_apply,(h.unique_dual x).exists.choose_spec u,
      (h.unique_dual y).exists.choose_spec u,map_add])
  map_smul' k x := h.ext_duals (fun u=>by
    change (h.unique_dual (k • x)).exists.choose u.homology=(k • (h.unique_dual x).exists.choose) u.homology
    rw [(h.unique_dual (k • x)).exists.choose_spec u,LinearMap.smul_apply,(h.unique_dual x).exists.choose_spec u,map_smul])

theorem spinSurfaceIntersection_generator_right (h : spinEmbeddedCirclesGenerate Y) (x : geometricSingularH1 Y) (u : SpinEmbeddedCircle Y) :
    spinSurfaceIntersection h x u.homology=u.dual x := (h.unique_dual x).exists.choose_spec u

theorem spinSurfaceIntersection_generator_left (h : spinEmbeddedCirclesGenerate Y) (u : SpinEmbeddedCircle Y) :
    spinSurfaceIntersection h u.homology=u.dual := h.ext_duals (fun v=>(spinSurfaceIntersection_generator_right h u.homology v).trans (v.dual_commute u))

theorem spinSurfaceIntersection_symmetric (h : spinEmbeddedCirclesGenerate Y) (x y : geometricSingularH1 Y) :
    spinSurfaceIntersection h x y=spinSurfaceIntersection h y x := by
  classical
  obtain ⟨I,inst,c,rep⟩ := h y
  rw [←rep,map_sum,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _=>by rw [spinSurfaceIntersection_generator_left,spinSurfaceIntersection_generator_right])

theorem spinSurfaceIntersection_alternating (h : spinEmbeddedCirclesGenerate Y) (x : geometricSingularH1 Y) :
    spinSurfaceIntersection h x x=0 := by
  classical
  let B := spinSurfaceIntersection h
  obtain ⟨I,inst,c,rep⟩ := h x
  have all (T : Finset I) : B (∑ i∈T,(c i).homology) (∑ i∈T,(c i).homology)=0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      let s := ∑ j∈T,(c j).homology
      change B (∑ j∈insert i T,(c j).homology) _=0
      rw [Finset.sum_insert hi]
      change B ((c i).homology+s) ((c i).homology+s)=0
      simp only [map_add,LinearMap.add_apply]
      have left : B (c i).homology (c i).homology=0 := (spinSurfaceIntersection_generator_right h _ _).trans (c i).dual_self
      have comm : B s (c i).homology=B (c i).homology s := spinSurfaceIntersection_symmetric h _ _
      rw [left,comm,show B s s=0 from ih,zero_add,add_zero]
      exact ZModModule.add_self _
  rw [←rep]
  exact all Finset.univ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSurfaceIntersection_alternating
