import TwoAxisHelicoid.PaperSpinPhysicalSaddleSmoothTransfer
import TwoAxisHelicoid.PaperSpinSaddleHeightLabels
import TwoAxisHelicoid.PaperSpinQuarticSaddleExterior
import TwoAxisHelicoid.PaperSpinQuarticCutMotion
import TwoAxisHelicoid.PaperSpinMorseMotionRestriction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y))
  (sq:IsSurfaceSpinSquare E μ)

include E μ sq in
theorem spin_actual_single_saddle_smooth_pants {f:Y→ℝ} (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) {h s η R:ℝ} (ep:0<η) (rp:0<R)
    (c:PartialDiffeomorph Rp Rp Y ℂ ∞) {p:Y} (ps:p∈c.source) (cz:c p=0) (disk:c.target=ball 0 R)
    (ss:s*s=1) (quad:∀y∈c.source,f y=h+s*((c y).re^2-(c y).im^2))
    (reg:∀y,f y∈Icc (h-η) (h+η) → y≠p → spinSurfaceRegularAt f y) :
    ∃ (J:Type) (_:Finite J) (k r:ℝ),k*k=1 ∧ 0<r ∧ r<1/4 ∧ ∀d:ℝ,0<d → d≤r →
      ∃ H:spinPhysicalMorseBand f h d ≃ₜ SpinSaddleCylinders J d ⊕ spinPhysicalMorseBand spinPlanarMorseHeight 0 d,
        ∀x,spinSaddlePhysicalHeight spinPlanarMorseHeight 0 k (H x)=f x.1-h ∧
          (SpinPhysicalCirclePatch _ _ _ _ H x ∨ SpinPhysicalRightPatch _ _ _ _ H x) := by
  let a:=min R (1/3)/16
  have ap:0<a:=div_pos (lt_min rp (by norm_num)) (by norm_num)
  have small:8*a<R:=by dsimp [a];linarith [min_le_left R (1/3),lt_min rp (by norm_num : (0:ℝ)<1/3)]
  have tiny:6*a<1/3:=by dsimp [a];linarith [min_le_right R (1/3)]
  have bound:(3*a)^2<1/4:=by nlinarith [sq_nonneg (1/2-3*a),mul_pos (show 0<1/2-3*a by linarith) (show 0<1/2+3*a by linarith)]
  obtain ⟨D⟩:=spinActualMorseExteriorRibbon E μ sq sf ep c ps cz disk ss ap (by linarith : 7*a<R) quad reg
  let _ : Fintype D.index:=D.finite
  have : Finite D.Other:=inferInstanceAs (Finite {i:D.index // i≠D.active false ∧ i≠D.active true})
  obtain ⟨w,sw,bounds,near,weight,out⟩:=spinMorseBlockWeight_extension c disk ap (by linarith) ps cz
  obtain ⟨K⟩:=spinSaddleCutData_of_weight c disk ap (by linarith : 6*a<R) quad weight out
  have cb:IsCompact (f ⁻¹' Icc (h-η) (h+η)):=(isClosed_Icc.preimage sf.continuous).isCompact
  obtain ⟨B⟩:=spinCriticalBandMotion_exists sf sw bounds ep cb near reg
  obtain ⟨v,L,⟨Q⟩⟩:=spinQuarticMorse_cut_motion ap tiny
  obtain ⟨G⟩:=spinQuartic_saddle_exterior ap bound
  let r:=min (min B.radius Q.radius) (1/8)
  have rr:0<r:=lt_min (lt_min B.positive Q.positive) (by norm_num)
  refine ⟨D.Other,inferInstance,spinSaddleTimeSign D.switched s,r,spinSaddleTimeSign_sq ss _,rr,(min_le_right ..).trans_lt (by norm_num : (1/8:ℝ)<1/4),?_⟩
  intro d dp dr
  have bb:d≤B.radius:=dr.trans ((min_le_left ..).trans (min_le_left ..))
  have qq:d≤Q.radius:=dr.trans ((min_le_left ..).trans (min_le_right ..))
  let H:=spinSaddleSplitHomeomorph K D.coordinates L G ss d
  let sg:=spinPlanarMorseHeight_smooth.contMDiff
  let A:=B.restrictedHomeomorph sf dp bb
  let C:=Q.restrictedHomeomorph sg dp qq
  refine ⟨spinSaddleUnlocalize H A C,?_⟩
  intro x
  refine ⟨spinSaddleUnlocalize_height K D.coordinates L G ss B Q sf sg dp bb qq x,?_⟩
  exact (spinSaddleSplit_smooth_patches K D.coordinates L G ss d (A.symm x)).imp
    (spinSaddleUnlocalize_left_smooth B Q sf sg dp bb qq H x) (spinSaddleUnlocalize_right_smooth B Q sf sg dp bb qq H x)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_single_saddle_smooth_pants
