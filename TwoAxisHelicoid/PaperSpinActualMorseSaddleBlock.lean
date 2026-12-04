import TwoAxisHelicoid.PaperSpinMorseSaddleBlockWeight
import TwoAxisHelicoid.PaperSpinMorsePhysicalFourArms

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Manifold Complex Filter
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinMorseSaddleBlock (f : Y→ℝ) (h : ℝ) (c : PartialDiffeomorph Rp Rp Y ℂ ∞) (s a : ℝ) where
  weight : Y→ℝ
  motion : SpinCriticalBandMotion f weight h
  physical : spinLocalizedMorseBand f weight h motion.radius ≃ₜ spinPhysicalMorseBand f h motion.radius
  inner : spinMorseOuterBand f weight h motion.radius (spinMorseOpenSquare c (4*a)) ≃ₜ
    spinMorseSaddleDisk (spinMorseBlockWeight a) s (4*a) motion.radius
  outer : (spinMorseOuterLevel f h (spinMorseClosedSquare c (2*a))ᶜ) × Icc (-motion.radius) motion.radius ≃ₜ
    spinMorseOuterBand f weight h motion.radius (spinMorseClosedSquare c (2*a))ᶜ
  overlap : ((Bool × Bool) × Ioo (2*a) (4*a)) × Icc (-motion.radius) motion.radius ≃ₜ
    spinMorseOuterBand f weight h motion.radius (spinMorseExteriorOverlap c (2*a) (4*a))
  cover : spinMorseOpenSquare c (4*a) ∪ (spinMorseClosedSquare c (2*a))ᶜ=univ

theorem spinActualMorseSaddleBlock [T2Space Y] [Nonempty Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : Y→ℝ} (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) {h s a R η : ℝ} (he : 0<η)
    (ck : IsCompact (f ⁻¹' Icc (h-η) (h+η))) (c : PartialDiffeomorph Rp Rp Y ℂ ∞)
    {p : Y} (hp : p∈c.source) (cz : c p=0) (disk : c.target=ball 0 R) (ap : 0<a) (small : 8*a<R)
    (sn : s≠0) (quadratic : ∀y∈c.source,f y=h+s*((c y).re^2-(c y).im^2))
    (reg : ∀y, f y∈Icc (h-η) (h+η) → y≠p → spinSurfaceRegularAt f y) :
    Nonempty (SpinMorseSaddleBlock f h c s a) := by
  obtain ⟨w,sw,bounds,near,inside,out⟩ := spinMorseBlockWeight_extension c disk ap (by linarith) hp cz
  obtain ⟨B⟩ := spinCriticalBandMotion_exists sf sw bounds he ck near reg
  refine ⟨w,B,B.homeomorph sf,spinMorseBandInnerChart f w _ _ _ _ _ _ c disk (by linarith) quadratic inside,
    spinMorseOuterBandProduct _ _ _ _ _ out,?_,spinMorseSquare_cover c disk (by linarith) (by linarith)⟩
  exact spinPhysicalFourStripProduct f w c disk (by positivity) (by linarith) (by linarith) sn quadratic (fun y hy=>out y hy.2)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinActualMorseSaddleBlock
