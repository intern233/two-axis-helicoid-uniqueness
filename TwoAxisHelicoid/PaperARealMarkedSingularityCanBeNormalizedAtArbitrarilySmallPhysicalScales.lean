import TwoAxisHelicoid.PaperAllNonaxialIdealLabelsOffTheEquatorOccurAtTrueSingularAxisPoints
import TwoAxisHelicoid.SurfacePositiveDilation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

/-- Simultaneously rescale actual label and high-curvature samples at one
true singular location. Both use exactly the same positive physical
scale, which may be prescribed arbitrarily small. -/
theorem raw_marked_singularity_gives_joint_original_concentration_after_any_dilation
    (s:PaperSurface)(D:s.carrier→ℂ){a:ℕ→ℝ}(pos:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){z:E3}{w:ℂ}
    (mark:w∈materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) D z)
    (sing:∀V∈𝓝 z,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    {c:ℝ}(cp:0<c){V:Set E3}(near:V∈𝓝 (c • z)){W:Set ℂ}(window:W∈𝓝 w)
    {ε:ℝ}(ep:0<ε)(K:ℝ):
    ∃b:ℝ,0<b ∧ b<ε ∧ ∃p q:s.carrier,
      b • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun x=>b • s.position x) p ∧
      b • coordinateToEuclidean (s.position q)∈V ∧ D q∈W:=by
  obtain ⟨q,sp,ang⟩:=mark
  let U: Set E3:=(fun x:E3=>c • x) ⁻¹' V
  have Uin:U∈𝓝 z:=(continuous_const_smul c).continuousAt near
  have cs:Tendsto (fun i=>c*a i) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=c)).mul sh
  obtain ⟨i,⟨p,hp,hc⟩,hq,hw,small⟩:=(Filter.Eventually.and (finer (sing U Uin (c*K)))
    ((sp.eventually Uin).and ((ang.eventually window).and (finer (cs.eventually_lt_const ep))))).exists
  have bp:0<c*a i:=mul_pos cp (pos i)
  have curvature(b:ℝ)(hb:0<b):surfaceCurvatureScale (fun x=>b • s.position x) p=surfaceCurvatureScale s.position p/b:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal hb 0 p
  rw [curvature _ (pos i)] at hc
  refine ⟨c*a i,bp,small,p,q i,?_,?_,?_,hw⟩
  · simpa only [U,mem_preimage,smul_smul] using hp
  · rw [curvature _ bp,lt_div_iff₀ bp]
    have h:=(lt_div_iff₀ (pos i)).mp hc
    linarith only [show K*(c*a i)=(c*K)*a i by ring,h]
  · simpa only [U,mem_preimage,smul_smul] using hq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_marked_singularity_gives_joint_original_concentration_after_any_dilation
