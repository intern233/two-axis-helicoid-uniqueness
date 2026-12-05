import TwoAxisHelicoid.PaperDeepMaterialOffsetsInPhysicalSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- On one component of increasingly large physical balls, its rescaled
curvature is uniformly small on every bounded set at a much smaller scale. -/
theorem deep_noncore_component_has_vanishing_scaled_curvature
    (s:PaperSurface) (core:s.carrier) (R d:ℕ→ℝ) (p:ℕ→s.carrier)
    (dp:∀i,0<d i) (rp:∀i,0<R i) (grow:Tendsto R atTop atTop)
    (ratio:Tendsto (fun i=>d i/R i) atTop (𝓝 0))
    (miss:∀i,p i∉connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 (R i)) core):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>(d i)⁻¹ • X q
    ∀A:ℝ,0<A→∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,
      (Y i ⁻¹' ball 0 A⊆X ⁻¹' ball 0 (R i)) ∧
      ∀q:s.carrier,q∈connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)→‖Y i q‖<A→
        surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q<η:=by
  intro X Y A ap η ep
  obtain ⟨ε,C,e,c,raw⟩:=original_noncore_pieces_have_universal_center_curvature
  obtain ⟨B,_,curv⟩:=raw s core
  have tend(k:ℝ):Tendsto (fun i=>k*(d i/R i)) atTop (𝓝 0):=by simpa only [mul_zero] using ratio.const_mul k
  filter_upwards [grow.eventually_ge_atTop B,(tend A).eventually (gt_mem_nhds (lt_min e zero_lt_one)),
    (tend C).eventually (gt_mem_nhds ep)] with i big near small
  have rawNorm(q:s.carrier):‖X q‖=d i*‖Y i q‖:=by
    change ‖X q‖=d i*‖(d i)⁻¹ • X q‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (dp i).le),←mul_assoc,mul_inv_cancel₀ (dp i).ne',one_mul]
  have near':A*d i < min ε 1*R i:=by
    apply (div_lt_iff₀ (rp i)).mp
    rwa [mul_div_assoc]
  have bd(q:s.carrier)(hq:‖Y i q‖<A):‖X q‖ < min ε 1*R i:=by
    rw [rawNorm]
    exact ((mul_lt_mul_of_pos_left hq (dp i)).trans_eq (mul_comm _ _)).trans near'
  refine ⟨?_,?_⟩
  · intro q hq
    apply mem_ball_zero_iff.mpr
    exact (bd q (mem_ball_zero_iff.mp hq)).trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right ε 1) (rp i).le)
  intro q hq loc
  have no:q∉connectedComponentIn (X ⁻¹' ball 0 (R i)) core:=by
    intro bad
    have eq:= (connectedComponentIn_eq hq).trans (connectedComponentIn_eq bad).symm
    exact miss i (eq ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,hq⟩))
  have est:=curv (R i) big q ((bd q loc).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (rp i).le)) no
  have law:surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q=surfaceCurvatureScale s.position q*d i:=by
    simpa only [sub_zero,div_inv_eq_mul] using positive_surface_dilation_curvature s.regular_charts s.minimal (inv_pos.mpr (dp i)) 0 q
  rw [law]
  exact (mul_le_mul_of_nonneg_right est (dp i).le).trans_lt (by simpa only [div_mul_eq_mul_div,mul_div_assoc] using small)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deep_noncore_component_has_vanishing_scaled_curvature
