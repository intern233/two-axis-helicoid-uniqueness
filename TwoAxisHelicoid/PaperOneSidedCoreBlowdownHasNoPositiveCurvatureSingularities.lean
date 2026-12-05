import TwoAxisHelicoid.PaperNoncoreOriginalCurvatureInCenteredBalls
import TwoAxisHelicoid.CurvatureScaleDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- If the positive height of each centered core component collapses, all
actual sheets strictly above the central plane have vanishing curvature.
The original genus core is never assumed to be a disk. -/
theorem positive_height_collapse_forces_original_curvature_decay_above_zero
    (s:PaperSurface)(core:s.carrier)(b:ℕ→ℝ)(bp:∀k,0<b k)(shr:Tendsto b atTop (𝓝 0))(n:E3):
    let X:=coordinateToEuclidean ∘ s.position
    (∀A ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>b i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→|max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε)→
    (∀A δ:ℝ,0<δ→∀ᶠ i:ℕ in atTop,∀q:s.carrier,let Y:=fun w=>b i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) core→inner ℝ (Y q) n<δ) ∧
    ∀A δ η:ℝ,0<A→0<δ→0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
      ‖b i • X q‖<A→δ≤ inner ℝ (b i • X q) n→surfaceCurvatureScale (fun w=>b i • s.position w) q<η:=by
  intro X collapse
  have base:Tendsto (fun i=>b i • X core) atTop (𝓝 (0:E3)):=by simpa only [zero_smul] using shr.smul_const (X core)
  have height:Tendsto (fun i=>inner ℝ (b i • X core) n) atTop (𝓝 0):=by simpa only [inner_zero_left] using base.inner (tendsto_const_nhds (x:=n))
  have cap(A δ:ℝ)(dp:0<δ):∀ᶠ i:ℕ in atTop,∀q:s.carrier,let Y:=fun w=>b i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) core→inner ℝ (Y q) n<δ:=by
    filter_upwards [height.eventually (gt_mem_nhds (half_pos dp)),collapse A (δ/2) (half_pos dp)] with i small row q Y inside
    have near:=row core q inside
    have c:max (inner ℝ (Y core) n) 0<δ/2:=max_lt small (half_pos dp)
    exact (le_max_left _ 0).trans_lt (by linarith only [(abs_lt.mp near).2,c])
  refine ⟨cap,?_⟩
  intro A δ η ap dp ep
  obtain ⟨ε,C,esp,cp,curv⟩:=original_noncore_pieces_have_universal_center_curvature
  obtain ⟨B,_,estimate⟩:=curv s core
  let T:=1+max (A/ε) (C/η)
  have ta:A/ε<T:=by dsimp [T];linarith only [le_max_left (A/ε) (C/η)]
  have tc:C/η<T:=by dsimp [T];linarith only [le_max_right (A/ε) (C/η)]
  have tp:0<T:=(div_pos ap esp).trans ta
  have posLim:Tendsto b atTop (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨shr,.of_forall bp⟩
  have grows:Tendsto (fun i=>T/b i) atTop atTop:=by simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp posLim).const_mul_atTop tp
  filter_upwards [grows.eventually_ge_atTop B,cap T δ dp] with i large row q near high
  let Y:=fun w=>b i • X w
  have scale(w):‖Y w‖=b i*‖X w‖:=by rw [show Y w=b i • X w from rfl,norm_smul,Real.norm_of_nonneg (bp i).le]
  have dom:(X ⁻¹' ball 0 (T/b i))=Y ⁻¹' ball 0 T:=by
    ext w
    change X w∈ball 0 (T/b i) ↔ Y w∈ball 0 T
    rw [mem_ball_zero_iff,mem_ball_zero_iff,scale,lt_div_iff₀ (bp i),mul_comm]
  have out:q∉connectedComponentIn (X ⁻¹' ball 0 (T/b i)) core:=fun c=>high.not_gt (row q (dom ▸ c))
  have small:‖X q‖<ε*(T/b i):=by
    change ‖Y q‖<A at near
    rw [scale] at near
    rw [←mul_div_assoc,lt_div_iff₀ (bp i)]
    linarith only [near,(div_lt_iff₀ esp).mp ta]
  have ctl:=estimate (T/b i) large q small out
  have tr:surfaceCurvatureScale (fun w=>b i • s.position w) q=surfaceCurvatureScale s.position q/b i:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 q
  rw [tr,div_lt_iff₀ (bp i)]
  have eq:C/(T/b i)=(C/T)*b i:=by rw [div_div_eq_mul_div];ring
  exact ctl.trans_lt (eq.trans_lt (mul_lt_mul_of_pos_right ((div_lt_iff₀ tp).mpr (by linarith only [(div_lt_iff₀ ep).mp tc])) (bp i)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_height_collapse_forces_original_curvature_decay_above_zero
