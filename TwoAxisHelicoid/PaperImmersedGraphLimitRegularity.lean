import TwoAxisHelicoid.MinimalGraphConformalDisk
import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.BoundedMinimalDiskLimit
import TwoAxisHelicoid.PaperFilledGraphCompactness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- A differentiable graph that contains the germ of a smooth minimal
immersion through its marked point is a smooth classical minimal graph
there. Invertibility of the horizontal projection follows from immersion. -/
theorem minimal_graph_regular_of_immersed_germ {X:ℂ→Fin 3→ℝ} {f:ℂ→ℝ} {b p:ℂ}
    (sX:ContDiffAt ℝ ∞ X b) (iX:Injective (fderiv ℝ X b)) (mX:coordinateMeanCurvature X b=0)
    (df:DifferentiableAt ℝ f p) (center:spatialGraphProjection 0 1 (X b)=p)
    (onGraph:∀ᶠ w in 𝓝 b,euclideanGraph f (spatialGraphProjection 0 1 (X w))=X w) :
    ContDiffAt ℝ ∞ f p ∧ MinimalGraphEquation f p := by
  let ψ:=spatialGraphProjection 0 1 ∘ X
  have sψ:ContDiffAt ℝ ∞ ψ b:=(spatialGraphProjection 0 1).contDiff.contDiffAt.comp b sX
  have dψ:=sψ.differentiableAt (by simp)
  have dg:DifferentiableAt ℝ (euclideanGraph f) (ψ b):=by
    rw [show ψ b=p from center]
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact reCLM.differentiableAt
    · exact imCLM.differentiableAt
    · exact df
  have g:euclideanGraph f ∘ ψ =ᶠ[𝓝 b] X:=onGraph
  have dgX: (fderiv ℝ (euclideanGraph f) (ψ b)).comp (fderiv ℝ ψ b)=fderiv ℝ X b:=
    (fderiv_comp b dg dψ).symm.trans g.fderiv_eq
  have inj:Injective (fderiv ℝ ψ b):=by
    intro v w h
    apply iX
    rw [←dgX]
    exact congrArg (fderiv ℝ (euclideanGraph f) (ψ b)) h
  let D:=fderiv ℝ ψ b
  let E:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv
  have derivative:HasFDerivAt ψ (E:ℂ→L[ℝ]ℂ) b:=dψ.hasFDerivAt
  let e:=sψ.toOpenPartialHomeomorph ψ derivative (by simp)
  have src:b∈e.source:=sψ.mem_toOpenPartialHomeomorph_source derivative (by simp)
  have ep:e b=p:=center
  have back:e.symm p=b:=ep ▸ e.left_inv src
  have se:ContDiffAt ℝ ∞ e.symm p:=ep ▸ sψ.to_localInverse derivative (by simp)
  have near:Tendsto e.symm (𝓝 p) (𝓝 b):=back ▸ se.continuousAt.tendsto
  have graph:euclideanGraph f =ᶠ[𝓝 p] X ∘ e.symm:=by
    filter_upwards [near.eventually onGraph,e.open_target.mem_nhds (ep ▸ e.map_source src)] with t h ht
    have h':euclideanGraph f (e (e.symm t))=X (e.symm t):=h
    rwa [e.right_inv ht] at h'
  have scomp:ContDiffAt ℝ ∞ (X ∘ e.symm) p:=(back.symm ▸ sX).comp p se
  have sg:=scomp.congr_of_eventuallyEq graph
  have sf:ContDiffAt ℝ ∞ f p:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 2).contDiff.contDiffAt.comp p sg
  refine ⟨sf,(euclideanGraph_zero_mean_curvature_iff (sf.of_le (by norm_num))).mp ?_⟩
  rw [coordinateMeanCurvature_congr graph]
  exact minimal_surface_reparametrization (back.symm ▸ sX.of_le (by norm_num : (2:ℕ∞ω)≤∞)) (se.of_le (by norm_num)) (back.symm ▸ mX)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimal_graph_regular_of_immersed_germ
