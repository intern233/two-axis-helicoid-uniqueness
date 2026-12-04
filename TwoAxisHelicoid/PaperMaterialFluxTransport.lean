import TwoAxisHelicoid.PaperMaterialSeparationFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff NormalGraphNorms

/-- On a genuine overlap the full covector, including the inverse sheet
separation, is transported exactly. The buffered word window also covers
terms whose active cutoff is supplied by a third chart. -/
theorem MaterialWordCharts.fluxField_matches {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    {G:MaterialDiskRoutes ι o Ω} [DecidableEq G.Edge] {N:ℕ} {D:G.Edge→ℤ} {H:ℂ→Set ℝ}
    {P:ι→(ℂ→ℝ)→Prop} (C:MaterialWordCharts G N D H P) (A:ℂ→GraphHeightJetSpace→ℝ)
    (χ:ι→ℂ→ℝ) (supported:∀ i,tsupport (χ i)⊆G.disk i) (φ:ℂ→ℝ) (n:ℕ) (pos:1≤N)
    (wide:Fintype.card G.Edge*n+Fintype.card G.Edge≤N)
    (i k:ι) {z:ℂ} (zi:z∈G.disk i) (zk:z∈G.disk k) (s:ℤ) :
    let w:=bufferedMaterialAmplitude n D
    C.fluxField A χ w φ z i s=C.fluxField A χ w φ z k (s+G.displacement D i k) := by
  classical
  intro w
  let e:G.Edge:=⟨(i,k),⟨z,zi,zk⟩⟩
  have jump:G.displacement D i k=D e:=G.displacement_eq D i k e.property
  have weights:=C.weights_match pos χ supported w i k s (show z∈G.disk i∩G.disk k from ⟨zi,zk⟩)
  by_cases zero : materialChartWeight G D χ w i s z=0
  · rw [C.fluxField_zero_of_weight A χ w φ z i s zero,
      C.fluxField_zero_of_weight A χ w φ z k _ (weights.symm.trans zero)]
  · have reach:s∈integerWordWindow D (Fintype.card G.Edge*n+Fintype.card G.Edge):=by
      by_contra off
      exact zero (congrFun (material_chart_weight_off_window G D n χ i s off) z)
    have hs:=integerWordWindow_mono D wide reach
    have hp:=integerWordWindow_mono D (Nat.le_succ N) hs
    have hq:=integerWordWindow_next D hs e
    rw [jump] at weights ⊢
    simp only [fluxField,dite_eq_left hp,dite_eq_left hq,weights]
    let lo := C.lower (⟨s,hp⟩:integerWordWindow D (N+1)) i
    let hi := C.upper (⟨s,hp⟩:integerWordWindow D (N+1)) i
    let lo' := C.lower (⟨s+D e,hq⟩:integerWordWindow D (N+1)) k
    let hi' := C.upper (⟨s+D e,hq⟩:integerWordWindow D (N+1)) k
    have near : G.disk i∩G.disk k∈𝓝 z := (isOpen_ball.inter isOpen_ball).mem_nhds ⟨zi,zk⟩
    have l : lo =ᶠ[𝓝 z] lo' := Filter.eventually_of_mem near (fun _ h=>(C.transition e s hs).1 h)
    have u : hi =ᶠ[𝓝 z] hi' := Filter.eventually_of_mem near (fun _ h=>(C.transition e s hs).2 h)
    exact separationFlux_germ _ _ l u

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.MaterialWordCharts.fluxField_matches
