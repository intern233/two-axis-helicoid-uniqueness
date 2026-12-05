import TwoAxisHelicoid.PaperOriginalEndConjugateHasZeroAxialDerivativeAlongAnyGenuineMaterialAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- The original physical axis lifts continuously through the actual
embedding. Its positive and negative tails have constant axial conjugate
heights, for the very same companion chosen on the original end. -/
theorem genuine_physical_axis_lifts_and_both_true_end_conjugate_tails_are_constant
    (s:PaperSurface){K:Set s.carrier}(core:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    (m:E3)(unit:‖m‖=1)(axis:∀u:ℝ,u • m∈s.image):
    ∃γ:ℝ→s.carrier,Continuous γ ∧ (∀u,coordinateToEuclidean (s.position (γ u))=u • m) ∧
      ∃B>0,∃hp hn:ℝ,(∀u:ℝ,B<u→inner ℝ m (coordinateToEuclidean (Y (γ u)))=hp) ∧
        (∀u:ℝ,u< -B→inner ℝ m (coordinateToEuclidean (Y (γ u)))=hn):=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨γ,sp⟩:∃γ:ℝ→s.carrier,∀u,X (γ u)=u • m:=by choose γ eq using axis;exact ⟨γ,eq⟩
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have cont:Continuous γ:=emb.isInducing.continuous_iff.mpr (show Continuous (X ∘ γ) by rw [show X ∘ γ=(fun u:ℝ=>u • m) from funext sp];fun_prop)
  obtain ⟨b,inc⟩:=(core.image emb.continuous).isBounded.subset_closedBall (0:E3)
  let B:=max 1 b
  have bp:0<B:=zero_lt_one.trans_le (le_max_left _ _)
  have out(u:ℝ)(large:B < |u|):γ u∉K:=by
    intro q
    have small:‖X (γ u)‖≤b:=mem_closedBall_zero_iff.mp (inc (mem_image_of_mem X q))
    rw [sp,norm_smul,unit,mul_one,Real.norm_eq_abs] at small
    linarith only [small,large,(le_max_right 1 b)]
  let m₀:=surfaceCartesianEquiv m
  have back:coordinateToEuclidean m₀=m:=surfaceCartesianEquiv.symm_apply_apply m
  have line(u:ℝ):s.position (γ u)=u • m₀:=by
    apply surfaceCartesianEquiv.symm.injective
    change X (γ u)=coordinateToEuclidean (u • m₀)
    rw [sp,map_smul,back]
  let f:=fun u=>inner ℝ m (coordinateToEuclidean (Y (γ u)))
  have der(u:ℝ)(large:B < |u|):HasDerivAt f 0 u:=by
    have fact:=true_material_axis_end_conjugate_has_zero_axial_derivative s K Y R law γ m₀ line (out u large)
    simpa only [back,f] using fact
  have pos(u:ℝ)(ub:B<u):HasDerivAt f 0 u:=der u (by rwa [abs_of_pos (bp.trans ub)])
  have neg(u:ℝ)(ub:u< -B):HasDerivAt f 0 u:=der u (by rw [abs_of_neg (by linarith only [bp,ub]:u<0)];linarith only [ub])
  refine ⟨γ,cont,sp,B,bp,f (B+1),f (-B-1),?_,?_⟩
  · intro u hu
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi B).isPreconnected (fun _ hx=>(pos _ hx).differentiableAt.differentiableWithinAt)
      (fun _ hx=>(pos _ hx).deriv) hu (by change B<B+1;linarith)
  · intro u hu
    exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (-B)).isPreconnected (fun _ hx=>(neg _ hx).differentiableAt.differentiableWithinAt)
      (fun _ hx=>(neg _ hx).deriv) hu (by change -B-1< -B;linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_physical_axis_lifts_and_both_true_end_conjugate_tails_are_constant

