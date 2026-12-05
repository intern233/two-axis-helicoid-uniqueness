import TwoAxisHelicoid.PaperOuterGaussTrapsEntireOriginalBallComponents
import TwoAxisHelicoid.PaperOriginalBoundedLengthPathsRetainIdealAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology unitInterval NNReal ENNReal RealInnerProductSpace Manifold ContDiff

/-- On a nonpunctured conformal annular end, the entire material component
through any point strictly above the support plane retains a single angular
label, including when many distinct sheets accumulate in the same place. -/
theorem every_outer_material_component_has_uniformly_small_ideal_oscillation
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀K:Set E3,IsCompact K→(∀x∈K,1≤ inner ℝ x n)→∀ε>0,∀ᶠ i:ℕ in atTop,∀q:s.carrier,
       a i • X q∈K→‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε)→
    (∀x:E3,1 < inner ℝ x n→∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • X q∈V→
      surfaceCurvatureScale (fun w=>a i • s.position w) q≤B)→
    ∀A δ ε:ℝ,0<δ→0<ε→∀ᶠ i:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>a i • X w
      1+δ≤ inner ℝ (Y p) n→q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→dist (d (j q)) (d (j p))<ε:=by
  intro X all curv A δ ε dp ep
  let b:ℝ≥0:=⟨4*(1+2*|A|),by positivity⟩
  let K:Set E3:=closedBall 0 (A+b) ∩ {z|1+δ/2≤ inner ℝ z n}
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have hi(x:E3)(hx:x∈K):1 < inner ℝ x n:=by linarith only [show 1+δ/2≤ inner ℝ x n from hx.2,dp]
  have off(x:E3)(hx:x∈K):x≠0:=by rintro rfl;have wrong:=hi _ hx;rw [inner_zero_left] at wrong;linarith
  have raw:=original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle s hs j jp normal hS d hd core rp target lim ap shr ck off
    (fun x hx=>curv x (hi x hx)) b ep
  have actual:=outer_material_gauss_controls_all_points_of_ambient_ball_components s (hs ▸ normal) a ap unit all A δ (δ/2) dp (half_pos dp)
  filter_upwards [raw,actual] with i track row p q Y high qv
  have pv:p∈connectedComponentIn (Y ⁻¹' ball 0 A) p:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,qv⟩)
  have inside:‖Y p‖<A:=mem_ball_zero_iff.mp (connectedComponentIn_subset (Y ⁻¹' ball 0 A) p pv)
  obtain ⟨_,_,γ,root,finish,len,full⟩:=(row p inside high).2 q qv
  have length:eVariationOn (Y ∘ γ) univ≤(b:ℝ≥0∞):=len.trans_eq (by change ENNReal.ofReal (b:ℝ)=(b:ℝ≥0∞);simp)
  have inK(t:unitInterval):Y (γ t)∈K:=by
    have bd:=dist_triangle (Y (γ t)) (Y p) 0
    rw [dist_zero_right,dist_zero_right] at bd
    have travel:dist (Y (γ t)) (Y p)≤(b:ℝ):=(full t).1
    exact ⟨mem_closedBall_zero_iff.mpr (by linarith only [inside,bd,travel]),by
       change 1+δ/2≤ inner ℝ (Y (γ t)) n
       linarith only [(abs_lt.mp (full t).2).1,high]⟩
  have h:=track γ length inK 1 0
  rwa [root,finish] at h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_outer_material_component_has_uniformly_small_ideal_oscillation
