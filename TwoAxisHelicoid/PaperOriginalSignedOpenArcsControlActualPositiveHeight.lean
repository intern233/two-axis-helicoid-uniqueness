import TwoAxisHelicoid.PaperAllRawMaterialHalfspacesHaveFixedIdealSigns
import TwoAxisHelicoid.PaperTrueHalfspaceMaterialLimitsGiveOriginalSublinearHeight
import TwoAxisHelicoid.PaperUnconditionalOriginalTwoAxisEquatorialEstimates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- Quantitative, original-surface estimates on every wrong-signed open
ideal arc, with the same material axis giving the actual equatorial C¹
and curvature control. The arbitrarily small coefficient is prescribed. -/
theorem no_fill_wrong_signed_height_is_sublinear_and_the_equator_is_asymptotically_flat
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    let X:=coordinateToEuclidean ∘ s.position
    (∀η:ℝ,0<η → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
       ‖X q‖*surfaceCurvatureScale s.position q≤32 ∧ (‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η)) ∧
    ∀w:RoundEndIdealCircle r,∀ε:ℝ,0<ε →
      (g w<0 → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → dist (d (j q)) (w:ℂ)<δ → inner ℝ (X q) m≤ε*‖X q‖) ∧
      (0<g w → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → dist (d (j q)) (w:ℂ)<δ → -(ε*‖X q‖)≤ inner ℝ (X q) m):=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,all⟩:=no_fill_entire_material_halfspaces_have_their_signed_ideal_labels
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro X;constructor
  · intro η ep;apply regular_equator_on_all_scales_gives_original_normal_and_curvature_cone s un orth _ ep
    intro a pos sh
    obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
    have shrink:=sh.comp inc.tendsto_atTop
    have flat:=(all (a ∘ k) shrink finer A org blow reg hits outside).1
    exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,flat,
      two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hS no horizontal vertical finer shrink A blow reg hits outside flat⟩
  intro w ε ep;constructor
  · intro neg
    apply absence_from_open_halfspace_in_all_raw_limits_bounds_original_positive_height s (d ∘ j) m (w:ℂ) _ ε ep
    intro a sh l finer P L A org blow reg hits outside x wx
    by_contra! pos
    exact neg.not_ge (((all a sh finer A org blow reg hits outside).2.2 x w wx).1 pos)
  · intro pos
    have bound:=absence_from_open_halfspace_in_all_raw_limits_bounds_original_positive_height s (d ∘ j) (-m) (w:ℂ) (by
      intro a sh l finer P L A org blow reg hits outside x wx
      rw [inner_neg_right,neg_nonpos]
      by_contra! neg
      exact pos.not_ge (((all a sh finer A org blow reg hits outside).2.2 x w wx).2 neg)) ε ep
    obtain ⟨δ,dp,B,bp,data⟩:=bound;refine ⟨δ,dp,B,bp,?_⟩
    intro q far near
    have eq:=data q far near
    rw [inner_neg_right] at eq;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_wrong_signed_height_is_sublinear_and_the_equator_is_asymptotically_flat
