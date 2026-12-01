import TwoAxisHelicoid.GraphPhysicalGeometry
import TwoAxisHelicoid.MinimalDiskDevelopedImmersion
import TwoAxisHelicoid.ActualNullDifferentialRegularity

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff ComplexConjugate

/-- A minimal graph over a disk produces an actual uniform conformal
disk with bounded finite Gauss coordinate. No slope or curvature bound
is assumed; the downward normal already lies in one hemisphere. -/
theorem minimal_graph_actual_conformal_disk {u : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (Rp : 0<R) (smooth : ∀ z∈ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z∈ball a R, MinimalGraphEquation u z) :
    ∃ (φ G : ℂ → ℂ), φ 0=a ∧ AnalyticOnNhd ℂ G (ball 0 (R/64)) ∧
      ∀ w∈ball 0 (R/64), φ w∈ball a (R/2) ∧ ‖G w‖≤6 ∧
        ContDiffAt ℝ ∞ φ w ∧
        HasFDerivAt (euclideanGraph u ∘ φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w := by
  let X := euclideanGraph u ∘ conjCLE
  have into {z : ℂ} {r : ℝ} (hz : z∈ball (conj a) r) : conj z∈ball a r := by
    have equal := conjLIE.dist_map z (conj a)
    change dist (conj z) (conj (conj a))=dist z (conj a) at equal
    rw [conj_conj] at equal
    exact mem_ball.mpr (equal.trans_lt hz)
  have first (z v : ℂ) : fderiv ℝ X z v=fderiv ℝ (euclideanGraph u) (conj z) (conj v) := by
    rw [conjCLE.comp_right_fderiv (f:=euclideanGraph u) (x:=z)]
    rfl
  have data (z : ℂ) (hz : z∈ball (conj a) R) : ContDiffAt ℝ ∞ X z ∧
      Function.Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0 := by
    have sm := smooth _ (into hz)
    have graph := euclideanGraph_contDiffAt sm
    refine ⟨graph.comp z conjCLE.contDiff.contDiffAt,?_,?_⟩
    · intro v w equal
      rw [first,first] at equal
      exact conjCLE.injective (euclideanGraph_immersion (sm.differentiableAt (by simp)) equal)
    · exact minimal_surface_reparametrization (graph.of_le (by norm_num))
        conjCLE.contDiff.contDiffAt
        ((euclideanGraph_zero_mean_curvature_iff (sm.of_le (by norm_num))).mpr (minimal _ (into hz)))
  obtain ⟨s,G,center,analytic,developed⟩ := minimal_disk_actual_developed_immersion
    (X:=X) (a:=conj a) (R:=R) (D:=1) (r:=R/64) Rp (by norm_num) (by positivity)
    (by linarith) data
    (fun z hz => reversed_graph_finite_gauss_hemisphere ((smooth _ (into hz)).differentiableAt (by simp)))
    (fun z hz v => by
      rw [one_mul,first]
      simpa only [norm_conj] using euclideanGraph_speed_lower
        ((smooth _ (into hz)).differentiableAt (by simp)) (conj v))
  let φ := conjCLE ∘ s
  have differential (w : ℂ) (hw : w∈ball 0 (R/64)) :
      HasFDerivAt (euclideanGraph u ∘ φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w :=
    (developed w hw).2.2.2
  obtain ⟨regular,_,_⟩ := actual_finite_gauss_primitive_regular isOpen_ball analytic differential
  let L : (Fin 3 → ℝ) →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))
  have recover : φ=L ∘ (euclideanGraph u ∘ φ) := by
    funext w
    rfl
  refine ⟨φ,G,?_,analytic,?_⟩
  · change conj (s 0)=a
    rw [center,conj_conj]
  · intro w hw
    refine ⟨into (developed w hw).1,(developed w hw).2.1,?_,differential w hw⟩
    rw [recover]
    exact L.contDiff.contDiffAt.comp w (regular w hw).contDiffAt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_graph_actual_conformal_disk
