import TwoAxisHelicoid.PaperDeepBallDisksExcludeCenterPathsOnOuterSide
import TwoAxisHelicoid.PaperOriginalHighCurvaturePathToCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- Curvature on *all* original sheets beyond a deep noncore cap tends to
zero after normalization by the closest material radius. -/
theorem true_deep_minima_force_flatness_on_every_outer_cap
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (R:ℕ→ℝ)(p:ℕ→s.carrier)(rp:∀i,0<R i)(grow:Tendsto R atTop atTop)
    (miss:∀i,p i∉connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 (R i)) core):
    let X:=coordinateToEuclidean ∘ s.position
    let d:=fun i=>‖X (p i)‖
    let Y:=fun i (q:s.carrier)=>(d i)⁻¹ • X q
    let v:=fun i=>Y i (p i)
    Tendsto d atTop atTop→Tendsto (fun i=>d i/R i) atTop (𝓝 0)→
    (∀i (w:ℂ),inner ℝ (X (p i)) (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ (p i)).symm) ((chartAt ℂ (p i)) (p i)) w))=0)→
    ∀A δ η:ℝ,0<A→0<δ→0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,‖Y i q‖<A→1+δ≤ inner ℝ (Y i q) (v i)→
      surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q<η:=by
  intro X d Y v high ratio ort A δ η ap del ep
  obtain ⟨ε,C,esp,cp,raw⟩:=original_high_curvature_marks_join_core_inside_ball
  obtain ⟨B,_,paths⟩:=raw s core
  let T:=1+max (A/ε) (C/η)
  have tc:T>C/η:=by dsimp [T];linarith only [le_max_right (A/ε) (C/η)]
  have ta:T>A/ε:=by dsimp [T];linarith only [le_max_left (A/ε) (C/η)]
  have tp:0<T:=(div_pos ap esp).trans ta
  have growT:Tendsto (fun i=>T*d i) atTop atTop:=high.const_mul_atTop tp
  have sep:=true_deep_minima_separate_outer_caps_from_core s core normal R p rp grow miss high ratio ort T tp δ del
  filter_upwards [growT.eventually_ge_atTop B,high.eventually_gt_atTop 0,sep] with i big dp exclude
  have scale(z):‖Y i z‖=(d i)⁻¹*‖X z‖:=by change ‖(d i)⁻¹ • _‖=_;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dp.le)]
  have eq(z):d i*‖Y i z‖=‖X z‖:=by rw [scale,←mul_assoc,mul_inv_cancel₀ dp.ne',one_mul]
  intro q small upper
  by_contra! large
  have curv:surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q=surfaceCurvatureScale s.position q*d i:=by
    simpa only [sub_zero,div_inv_eq_mul] using positive_surface_dilation_curvature s.regular_charts s.minimal (inv_pos.mpr dp) 0 q
  have near:‖X q‖<ε*(T*d i):=by
    rw [←eq q]
    calc
      _<d i*A:=mul_lt_mul_of_pos_left small dp
      _<ε*(T*d i):=by nlinarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ esp).mp ta) dp]
  have blow:C/(T*d i)<surfaceCurvatureScale s.position q:=by
    apply (div_lt_iff₀ (mul_pos tp dp)).mpr
    rw [curv] at large
    nlinarith only [(div_lt_iff₀ ep).mp tc,mul_le_mul_of_nonneg_left large tp.le]
  obtain ⟨γ,inside⟩:=paths (T*d i) big q near blow
  apply exclude q upper γ
  intro t
  apply (mul_lt_mul_iff_right₀ dp).mp
  rw [eq]
  exact (inside t).trans_eq (mul_comm _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_deep_minima_force_flatness_on_every_outer_cap
