import TwoAxisHelicoid.PaperOriginalSignedOpenArcsControlActualPositiveHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- In each wrong signed window the whole unfavorable height region, plus
a definite cone on its other side, has almost vertical unoriented Gauss
normal and uniformly small unscaled curvature outside a compact ball. -/
theorem no_fill_wrong_signed_height_regions_have_uniform_original_Gauss_and_curvature_control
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
    ∀η:ℝ,0<η → ∃θ>0,∀w:RoundEndIdealCircle r,
      let good:=fun q:s.carrier=>‖X q‖*surfaceCurvatureScale s.position q≤32 ∧ (‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η)
      (g w<0 → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → dist (d (j q)) (w:ℂ)<δ → -(θ*‖X q‖)≤ inner ℝ (X q) m → good q) ∧
      (0<g w → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → dist (d (j q)) (w:ℂ)<δ → inner ℝ (X q) m≤θ*‖X q‖ → good q):=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,equator,material⟩:=no_fill_wrong_signed_height_is_sublinear_and_the_equator_is_asymptotically_flat
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro X η ep
  obtain ⟨δ,dp,R₀,rp₀,e⟩:=equator η ep
  let θ:=δ/2
  have tp:0<θ:=half_pos dp
  have td:θ<δ:=half_lt_self dp
  refine ⟨θ,tp,?_⟩
  intro w good
  have tilt(q:s.carrier)(h:R₀≤‖X q‖)(lo:-(θ*‖X q‖)≤ inner ℝ (X q) m)(hi:inner ℝ (X q) m≤θ*‖X q‖):good q:=by
    apply e q h
    have np:0<‖X q‖:=rp₀.trans_le h
    rw [real_inner_smul_left,inv_mul_eq_div,abs_lt]
    constructor
    · apply (lt_div_iff₀ np).mpr
      have z:=mul_lt_mul_of_pos_right td np;linarith
    · exact (div_lt_iff₀ np).mpr (hi.trans_lt (mul_lt_mul_of_pos_right td np))
  constructor
  · intro neg;obtain ⟨t,pt,B,pb,sig⟩:=(material w θ tp).1 neg
    refine ⟨t,pt,max B R₀,pb.trans_le (le_max_left _ _),?_⟩
    intro q high ne lo
    exact tilt q ((le_max_right _ _).trans high) lo (sig q ((le_max_left _ _).trans high) ne)
  · intro pos;obtain ⟨t,pt,B,pb,sig⟩:=(material w θ tp).2 pos
    refine ⟨t,pt,max B R₀,pb.trans_le (le_max_left _ _),?_⟩
    intro q high ne hi
    exact tilt q ((le_max_right _ _).trans high) (sig q ((le_max_left _ _).trans high) ne) hi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_wrong_signed_height_regions_have_uniform_original_Gauss_and_curvature_control
