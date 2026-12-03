import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Two sequences on the same actual surfaces tending to one regular
spatial point have the same limiting unoriented normal, even when they
belong to distinct sheets. -/
theorem raw_same_spatial_center_normal_kernels {s:PaperSurface} {N:E3→E3}
    (normal:IsGeometricUnitNormalField s.image N) (a:ℕ→ℝ) (positive:∀ j,0<a j)
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (p q:ℕ→s.carrier) {x:E3}
    (cp:Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) atTop (𝓝 x))
    (cq:Tendsto (fun j=>a j • coordinateToEuclidean (s.position (q j))) atTop (𝓝 x))
    (bound:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ w:s.carrier,a j • coordinateToEuclidean (s.position w)∈V →
      surfaceCurvatureScale (fun v=>a j • s.position v) w≤B)
    {b c:E3} (ub:‖b‖=1) (uc:‖c‖=1)
    (nb:Tendsto (fun j=>N (coordinateToEuclidean (s.position (p j)))) (l:Filter ℕ) (𝓝 b))
    (nc:Tendsto (fun j=>N (coordinateToEuclidean (s.position (q j)))) (l:Filter ℕ) (𝓝 c)) :
    ∀ w:Fin 3→ℝ,⟪coordinateToEuclidean w,b⟫_ℝ=0 ↔ ⟪coordinateToEuclidean w,c⟫_ℝ=0 := by
  obtain ⟨V,near,B,bounded⟩:=bound
  have patches (p:ℕ→s.carrier) (cp:Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) atTop (𝓝 x)) :
      ∃ P:ActualRegularLimitPatch s a l univ x,∀ᶠ j in atTop, P.parameter j 0=p j := by
    obtain ⟨ψ,X,cent,pt,an,hm,jets,dd,vl,dl⟩:=paper_regular_centered_limit_patch_along s l finer a positive p cp near B bounded
      (L:=univ) (fun y h=>False.elim (h (mem_univ y)))
    exact ⟨⟨ψ,X,pt,an,hm,fun z hz=>(jets z hz).1,fun z hz=>(jets z hz).2.1,
      fun z hz=>(jets z hz).2.2,dd,vl,dl⟩,cent⟩
  obtain ⟨P,atP⟩:=patches p cp
  obtain ⟨Q,atQ⟩:=patches q cq
  have z0:(0:ℂ)∈ball 0 (1/4096) := mem_ball_self (by norm_num)
  have same:=P.same_tangent_plane positive Q z0 z0 (surfaceCartesianEquiv.symm.injective (P.center.trans Q.center.symm))
  have up:=actual_patch_center_normal_limit positive P normal ub (nb.congr' (by filter_upwards [finer atP] with j h;rw [h]))
  have uq:=actual_patch_center_normal_limit positive Q normal uc (nc.congr' (by filter_upwards [finer atQ] with j h;rw [h]))
  intro w
  rw [←up w,←uq w,same]
end
end TwoAxisHelicoid.Paper
