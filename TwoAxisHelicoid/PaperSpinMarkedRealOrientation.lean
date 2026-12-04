import TwoAxisHelicoid.PaperSpinMarkedRealDiffeomorphism
import TwoAxisHelicoid.PaperSpinChartOrientation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology Metric
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F : X→Z}
variable (S : SpinMarkedHolomorphicCover F) (src : ∀ x, SpinReferenceAnalytic (S.patch x).src) (t : Icc (0:ℝ) 1)

include src in
theorem SpinMarkedHolomorphicCover.marking_orientation (y : S.Fiber t) :
    0<LinearMap.det (mfderiv Rp Rp (S.forget t) y).toLinearMap := by
  let x := S.forget t y
  let c := chartAt ℂ y
  let e := chartAt ℂ x
  have hmem : S.member t.1 c := chart_mem_atlas ℂ y
  obtain ⟨j,p,W,tW,cW⟩ := hmem
  let u : W.time := ⟨t.1,tW⟩
  let A := S.patch j
  let z := c y
  have hY : y∈c.source := mem_chart_source ℂ y
  have hy : y∈(W.chart u).source := cW ▸ hY
  have hZ : z∈(W.chart u).target := cW ▸ c.map_source hY
  have hzs : z∈closedBall 0 (2*W.radius) := ball_subset_closedBall hZ
  let v := (W.plane u).symm z
  have hv : v∈A.src.target := (W.inverse_valid u z hzs).1
  have hpoint : A.src.symm v = x := by
    change (W.chart u).symm z = x
    rw [←cW]
    exact c.left_inv hY
  have hread : v∈(A.src.symm.trans e).source := ⟨hv,by change A.src.symm v∈e.source; rw [hpoint]; exact mem_chart_source ℂ x⟩
  have hregular : SpinReferenceAnalytic e :=
    ⟨fun _ h=>(contMDiffOn_chart (I:=Cp) (n:=ω) (x:=x)).contMDiffAt (e.open_source.mem_nhds h),
     fun _ h=>(contMDiffOn_chart_symm (I:=Cp) (n:=ω) (x:=x)).contMDiffAt (e.open_target.mem_nhds h)⟩
  obtain ⟨d,dn,dh⟩ := spinReferenceTransition_nonzero (src j) hregular hread
  have hi := (W.plane_inverse_smooth (t:=u) t.2 hzs).differentiableAt (by simp)
  have K := dh.complexToReal_fderiv.comp z hi.hasFDerivAt
  rw [←spin_raw_mark_derivative ((S.forget_smooth src t y).mdifferentiableAt (by simp))]
  change 0 < LinearMap.det (fderiv ℝ (fun w=>e (S.forget t (c.symm w))) z).toLinearMap
  have eq : (fun w=>e (S.forget t (c.symm w))) = ((A.src.symm.trans e) ∘ (W.plane u).symm) := by
    rw [cW];rfl
  rw [eq,K.fderiv]
  change 0<LinearMap.det (((d • (1:SpinPlaneEnd)).toLinearMap).comp (fderiv ℝ (W.plane u).symm z).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (spinScalarJacobian_pos dn) (W.inverse_jacobian t.2 hzs)
  
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMarkedHolomorphicCover.marking_orientation
