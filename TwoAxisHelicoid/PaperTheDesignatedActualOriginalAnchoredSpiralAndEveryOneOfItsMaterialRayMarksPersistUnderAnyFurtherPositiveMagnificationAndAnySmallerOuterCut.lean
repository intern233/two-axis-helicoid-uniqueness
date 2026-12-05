import TwoAxisHelicoid.PaperAnySelectedAlmostFlatOriginalLogarithmicSpiralRescalesExactlyByARealTranslationOfItsLogarithmicChartAndMayBeRestrictedToAnySmallerOuterPhysicalRadius
import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff Manifold
theorem a_further_positive_magnification_and_a_smaller_outer_cut_preserve_the_actual_anchored_original_spiral_its_frame_all_its_ray_marks_and_its_own_short_inner_anchor
    (s:PaperSurface){a c ℓ L B σ b:ℝ}{N:ℕ}(ap:0<a)(cp:0<c)(lp:0<ℓ)(Lp:0<L)(bp:0<B)(lim:B≤c*L)(p:s.carrier):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let Y:=fun q:s.carrier=>a • s.position q
    let X':=fun q:s.carrier=>(c*a) • coordinateToEuclidean (s.position q)
    let Y':=fun q:s.carrier=>(c*a) • s.position q
    let ψ:=fun z:ℂ=>z-(Real.log c:ℂ)
    ∀G:OriginalAnchoredBlowupGraph X Y p ℓ L N σ b,∃H:OriginalAnchoredBlowupGraph X' Y' p (c*ℓ) B N σ b,
      H.T=G.T ∧ H.Ψ=G.Ψ ∘ ψ ∧ H.α=G.α ∧ H.u=fun z=>c*G.u (ψ z):=by
  intro X Y X' Y' ψ G
  have cap:=mul_pos cp ap
  have cur(v:s.carrier):surfaceCurvatureScale Y' v=surfaceCurvatureScale Y v/c:=by
    have A:=positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 v
    have C:=positive_surface_dilation_curvature s.regular_charts s.minimal cap 0 v
    simp only [sub_zero] at A C
    change surfaceCurvatureScale (fun z=> (c*a) • s.position z) v=surfaceCurvatureScale (fun z=>a • s.position z) v/c
    rw [A,C];ring
  have curve:(fun v=>surfaceCurvatureScale Y v/c)=surfaceCurvatureScale Y':=funext fun v=>(cur v).symm
  have relative:(fun v=>c • (Y v-Y p))=fun v=>Y' v-Y' p:=by
    funext v
    dsimp only [Y,Y'];rw [smul_sub,smul_smul,smul_smul]
  obtain ⟨valid,scaled⟩:=positive_dilation_of_a_selected_true_logarithmic_spiral_is_the_real_translation_of_its_material_chart_with_the_same_slope_bound_and_inverse_dilated_curvature_on_every_smaller_outer_radius G.graph cp (div_pos lp (by norm_num)) Lp bp lim
  have prod:c*(ℓ/4)=(c*ℓ)/4:=by ring
  rw [prod] at valid scaled
  rw [relative,curve] at scaled
  let f:=fun z=>c*G.u (ψ z)
  have shift(z:ℂ):ψ (z+logarithmicGraphStep)=ψ z+logarithmicGraphStep:=by dsimp only [ψ];abel
  have scale(u v:s.carrier):dist (X' u) (X' v)=c*dist (X u) (X v):=by
    change dist ((c*a) • _) ((c*a) • _)=c*dist (a • _) (a • _)
    rw [←smul_smul,←smul_smul,dist_smul₀,Real.norm_of_nonneg cp.le]
  let H:OriginalAnchoredBlowupGraph X' Y' p (c*ℓ) B N σ b:={
    T:=G.T,Ψ:=G.Ψ ∘ ψ,u:=f,α:=G.α,graph:=scaled
    embedded:=by
      intro z hz w hw same
      have eq:=G.embedded (valid z hz) (valid w hw) same
      change z-(Real.log c:ℂ)=w-(Real.log c:ℂ) at eq
      exact sub_left_inj.mp eq
    separation:=by
      intro z hz hs inn
      have st:ψ z+logarithmicGraphStep∈almostFlatLogRegion (ℓ/4) L G.α N:=by rw [←shift];exact valid _ hs
      have re:(ψ z).re=Real.log ℓ:=by change z.re-Real.log c=_;rw [inn,Real.log_mul cp.ne' lp.ne'];ring
      have sep:=G.separation (ψ z) (valid z hz) st re
      have eq:sublinearSepSeparation f z=c*sublinearSepSeparation G.u (ψ z):=by dsimp only [sublinearSepSeparation,f];rw [shift];ring
      rw [eq,abs_mul,abs_of_pos cp]
      nlinarith only [mul_le_mul_of_nonneg_left sep cp.le]
    inner_anchor:=by
      obtain ⟨θ,lo,hi,path⟩:=G.inner_anchor
      have here:ψ ((Real.log (c*ℓ):ℂ)+(θ:ℂ)*I)=(Real.log ℓ:ℂ)+(θ:ℂ)*I:=by
        dsimp only [ψ];rw [Real.log_mul cp.ne' lp.ne',Complex.ofReal_add];abel
      refine ⟨θ,lo,hi,?_⟩
      rw [Function.comp_apply,here]
      convert HasShortPhysicalPath.of_dist_scale cp scale path using 1
      ring}
  exact ⟨H,rfl,rfl,rfl,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_further_positive_magnification_and_a_smaller_outer_cut_preserve_the_actual_anchored_original_spiral_its_frame_all_its_ray_marks_and_its_own_short_inner_anchor
