import TwoAxisHelicoid.PaperHorizontalProjectionInAGraphFrameIsContractive
import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem the_true_physical_halfspace_ceiling_in_the_orthogonal_frame_of_an_aligned_original_blowup_graph_is_a_small_slope_affine_plane_whose_signed_separation_is_exactly_the_physical_height_deficit
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ L σ b:ℝ}{N:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun v=>a • coordinateToEuclidean (s.position v)) (fun v=>a • s.position v) q ℓ L N σ b)
    {n:E3}(unit:‖n‖=1)(aligned:‖graphFrameHorizontal G.T n‖≤1/4)(c:ℝ):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let k:=G.T (surfaceCartesianEquiv n) 2
    ∃P:ℂ→L[ℝ]ℝ,(P 1)^2+(P I)^2≤1/4 ∧ 1/2≤|k| ∧ |k|≤1 ∧
      ∀w∈almostFlatLogRegion (ℓ/4) L G.α N, c-inner ℝ (X (G.Ψ w)) n =
        k*((c-inner ℝ (X q) n)/k+P (Complex.exp w)-G.u w):=by
  intro X k
  let F:=G.T (surfaceCartesianEquiv n)
  let P:ℂ→L[ℝ]ℝ:=(-F 0/k) • Complex.reCLM+(-F 1/k) • Complex.imCLM
  have norm:=graphFrameHorizontal_norm_identity G.T G.graph.orthogonal n
  rw [unit,one_pow] at norm
  have large:1/2≤|k|:=by
    change (1:ℝ)/2≤|G.T (surfaceCartesianEquiv n) 2|
    nlinarith only [norm,sq_abs (G.T (surfaceCartesianEquiv n) 2),abs_nonneg (G.T (surfaceCartesianEquiv n) 2),mul_self_le_mul_self (norm_nonneg _) aligned]
  have narrow:|k|≤1:=by
    change |G.T (surfaceCartesianEquiv n) 2|≤1
    nlinarith only [norm,sq_abs (G.T (surfaceCartesianEquiv n) 2),abs_nonneg (G.T (surfaceCartesianEquiv n) 2),sq_nonneg ‖graphFrameHorizontal G.T n‖]
  have kn:k≠0:=fun hz=>(by rw [hz,abs_zero] at large;linarith)
  have normh:‖graphFrameHorizontal G.T n‖^2=(F 0)^2+(F 1)^2:=by rw [Complex.sq_norm,Complex.normSq_apply];change F 0*F 0+F 1*F 1=_;ring
  have pe(x:ℂ):P x=(-F 0/k)*x.re+(-F 1/k)*x.im:=rfl
  refine ⟨P,?_,large,narrow,?_⟩
  · simp only [pe,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero,div_pow,neg_sq,←add_div]
    apply (div_le_iff₀ (sq_pos_of_ne_zero kn)).mpr
    nlinarith only [normh,show (1:ℝ)/2≤|k| from large,mul_self_le_mul_self (norm_nonneg _) aligned,mul_self_le_mul_self (by norm_num:0≤(1:ℝ)/2) large,sq_abs k]
  intro w hw
  have h:=G.graph.graph w hw
  have dot:=G.graph.orthogonal (a • s.position (G.Ψ w)-a • s.position q) (surfaceCartesianEquiv n)
  have rhs:(a • s.position (G.Ψ w)-a • s.position q) ⬝ᵥ surfaceCartesianEquiv n=inner ℝ (X (G.Ψ w)) n-inner ℝ (X q) n:=by
    rw [←disk_cartesian_inner,map_sub,map_smul,map_smul,surfaceEuclidean_toCartesian,inner_sub_left]
  rw [h,rhs] at dot
  change logarithmicGraph G.u w ⬝ᵥ F = inner ℝ (X (G.Ψ w)) n-inner ℝ (X q) n at dot
  simp only [dotProduct,Fin.sum_univ_three,logarithmicGraph,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at dot
  change (Complex.exp w).re*F 0+(Complex.exp w).im*F 1+G.u w*k=inner ℝ (X (G.Ψ w)) n-inner ℝ (X q) n at dot
  rw [pe]
  calc
    _ = c-inner ℝ (X q) n-(Complex.exp w).re*F 0-(Complex.exp w).im*F 1-G.u w*k:=by linarith only [dot]
    _ = _:=by field_simp;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_physical_halfspace_ceiling_in_the_orthogonal_frame_of_an_aligned_original_blowup_graph_is_a_small_slope_affine_plane_whose_signed_separation_is_exactly_the_physical_height_deficit
