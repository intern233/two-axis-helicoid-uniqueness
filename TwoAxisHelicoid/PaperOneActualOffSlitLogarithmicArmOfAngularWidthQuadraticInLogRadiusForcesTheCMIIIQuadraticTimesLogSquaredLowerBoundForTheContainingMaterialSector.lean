import TwoAxisHelicoid.PaperTheTruePhysicalAreaOfAnyInjectedSmoothLogarithmicSectorPatchOnAnOriginalSurfaceDominatesItsPolarAreaOnArbitraryOpenDomains
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

/-- One side of the slit only. The angular coordinate is measured past the chosen central turn edge, so the central sheet has been removed. The moving outer angular edge has width c (log radial distance)^2. -/
def OffSlitQuadraticLogArm (α c R:ℝ):Set ℂ:={z|0<z.re ∧ z.re<Real.log R ∧ α<z.im ∧ z.im<α+c*z.re^2}

/-- The original area of the part of a genuine material sector containing the indicated single off-slit arm has the CM III lower growth. The proof counts multiplicity through the injective lift on a dyadic annulus; no total area or stability estimate is assumed. -/
theorem one_true_off_slit_material_arm_of_quadratic_logarithmic_angular_width_forces_a_quadratic_times_log_squared_rescaled_sector_area_lower_bound
    {s:PaperSurface}{a:ℝ}(ap:0<a){p:s.carrier}{T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    {φ:ℂ→s.carrier}{u:ℂ→ℝ}{R c α:ℝ}(large:4≤R)(cp:0<c){V:Set s.carrier}
    (inj:InjOn φ (OffSlitQuadraticLogArm α c R))(sm:∀z∈OffSlitQuadraticLogArm α c R,ContDiffAt ℝ ∞ u z)
    (orthogonal:∀v w,T v ⬝ᵥ T w=v ⬝ᵥ w)(graph:∀z∈OffSlitQuadraticLogArm α c R,T (a • s.position (φ z)-a • s.position p)=logarithmicGraph u z)
    (sector:MapsTo φ (OffSlitQuadraticLogArm α c R) V):
    ENNReal.ofReal ((c*Real.log 2/16)*R^2*(Real.log R)^2)≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea V:=by
  have rp:0<R:=by linarith
  have r2:0<R/2:=by positivity
  have log2:=Real.log_pos (show 1<(2:ℝ) by norm_num)
  have lp:0<Real.log R:=Real.log_pos (by linarith)
  have dbl:2*Real.log 2≤Real.log R:=by
    have v:=Real.log_le_log (by norm_num:0<(2:ℝ)*2) (by linarith:2*2≤R)
    rw [Real.log_mul (by norm_num) (by norm_num)] at v
    linarith
  have cut:Real.log (R/2)=Real.log R-Real.log 2:=Real.log_div rp.ne' (by norm_num)
  let w:=c*(Real.log R)^2/4
  let U:Set ℂ:={z|Real.log (R/2)<z.re ∧ z.re<Real.log R ∧ α<z.im ∧ z.im<α+w}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have sub:U⊆OffSlitQuadraticLogArm α c R:=by
    intro z hz
    obtain ⟨lo,hi,az,za⟩:=hz
    have half:Real.log R/2<z.re:=by linarith only [lo,cut,dbl]
    have pos:0<z.re:=by linarith only [half,lp]
    have square: (Real.log R/2)^2≤z.re^2:=sq_le_sq' (by linarith only [pos,lp]) half.le
    refine ⟨pos,hi,az,?_⟩
    dsimp only [w] at za
    nlinarith only [za,mul_le_mul_of_nonneg_left square cp.le]
  have lower:∀z∈U,R/2≤Real.exp z.re:=fun z hz=>by rw [←Real.exp_log r2];exact Real.exp_le_exp.mpr hz.1.le
  have area:=an_injected_smooth_logarithmic_patch_on_any_open_domain_of_an_original_surface_has_true_rescaled_area_at_least_its_lebesgue_area_times_the_squared_inner_radius ap op (inj.mono sub) (fun z hz=>sm z (sub hz)) orthogonal (fun z hz=>graph z (sub hz)) r2 lower
  have vol:volume U=ENNReal.ofReal (Real.log 2)*ENNReal.ofReal w:=by
    rw [show volume U=ENNReal.ofReal (Real.log R-Real.log (R/2))*ENNReal.ofReal (α+w-α) from log_rectangle_volume _ _ _ _,cut]
    ring_nf
  rw [vol,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) log2.le)] at area
  have alg:(R/2)^2*Real.log 2*w=(c*Real.log 2/16)*R^2*(Real.log R)^2:=by dsimp only [w];ring
  rw [alg] at area
  exact area.trans (mul_le_mul_of_nonneg_left (measure_mono (image_subset_iff.mpr (fun z hz=>sector (sub hz)))) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_true_off_slit_material_arm_of_quadratic_logarithmic_angular_width_forces_a_quadratic_times_log_squared_rescaled_sector_area_lower_bound
