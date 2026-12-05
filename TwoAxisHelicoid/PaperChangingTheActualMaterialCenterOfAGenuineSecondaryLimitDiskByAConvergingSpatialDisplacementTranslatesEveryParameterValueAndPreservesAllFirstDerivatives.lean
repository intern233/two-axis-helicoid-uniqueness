import TwoAxisHelicoid.PaperEveryGenuineMaterialCenteredSecondaryZoomCarriesARegularMinimalLeafAtlasOnItsActualSpaceTraceOffExactlyItsTrueCurvatureConcentrations
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace Laplacian
open scoped Topology
/-- Exact re-centering identity on the original material, before taking
any limits. -/
theorem centered_original_dilations_differ_exactly_by_the_position_of_the_new_material_center
    {s:PaperSurface}(p q y:s.carrier)(a:ℝ):
    centeredCurvatureDilation s.position q a y=
      centeredCurvatureDilation s.position p a y-centeredCurvatureDilation s.position p a q:=by
  simp only [centeredCurvatureDilation,smul_sub]
  abel

/-- The same genuine limit disk, expressed in original dilation coordinates
based at a different moving material point. All original parameter maps
are retained. -/
def CenteredOriginalLimitDisk.recenterAtMovingOriginalMark
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}
    (G:CenteredOriginalLimitDisk s q b l)(p:ℕ→s.carrier){v:Fin 3→ℝ}
    (lim:Tendsto (fun i=>centeredCurvatureDilation s.position (q i) (b i) (p i)) (l:Filter ℕ) (𝓝 v)):
    CenteredOriginalLimitDisk s p b l:=by
  let d:=fun i=>centeredCurvatureDilation s.position (q i) (b i) (p i)
  let A:=fun i=>centeredCurvatureDilation s.position (q i) (b i) ∘ G.parameter i
  let B:=fun i=>centeredCurvatureDilation s.position (p i) (b i) ∘ G.parameter i
  have eq(i):B i=fun z=>A i z-d i:=funext (fun z=>centered_original_dilations_differ_exactly_by_the_position_of_the_new_material_center _ _ _ _)
  let U:=ball (0:ℂ) G.radius
  refine ⟨G.radius,G.positive,G.parameter,fun z=>G.position z-v,G.analytic.sub analyticOnNhd_const,fun z hz=>(G.harmonic z hz).sub (harmonicAt_const _),?_,?_,?_,?_,?_⟩
  · intro z hz
    simpa only [ConformalCoordinateDerivatives,Pi.sub_apply,fderiv_sub_const] using G.conformal z hz
  · intro z hz
    simpa only [fderiv_sub_const] using G.regular z hz
  · intro i z iz
    change DifferentiableAt ℝ (B i) z
    rw [eq]
    exact (G.differentiable i z iz).sub_const _
  · change TendstoLocallyUniformlyOn B (fun z=>G.position z-v) (l:Filter ℕ) U
    have uniform := (lim.tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn
    have sub:=G.values.sub uniform
    rw [funext eq]
    convert sub using 1
  · change TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (B i)) _ _ _
    have d1(i):fderiv ℝ (B i)=fderiv ℝ (A i):=by funext z;rw [eq,fderiv_sub_const]
    have d2:fderiv ℝ (fun z=>G.position z-v)=fderiv ℝ G.position:=by funext z;rw [fderiv_sub_const]
    rw [funext d1,d2]
    exact G.derivatives
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.recenterAtMovingOriginalMark
