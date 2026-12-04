import TwoAxisHelicoid.PaperSameScaleMaterialDisksOnPrescribedPlane
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The set-theoretically identified complete central leaves give the full atlas
notion of a flat physical plane, including tangency in all genuine patches. -/
theorem BlowdownRegularAtlas.flat_plane_of_concentration_leaves
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (iso:P⊆{0}) {n:E3} (unit:‖n‖=1) (support:∀y,inner ℝ y n=0→y∈L)
    (planar:∀y,inner ℝ y n=0→y∉P→A.leaf y={z:E3|inner ℝ z n=0}\P):
    IsFlatBlowdownPlane A n 0:=by
  let v:=concentrationPlaneInclusion unit 1
  have perp:inner ℝ v n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates unit) 1).property
  have live:v∉P:=by
    intro mem
    have zero:v=0:=iso mem
    have norm:‖v‖=‖(1:ℂ)‖:=(concentrationPlaneProjection_properties unit).2.2.2 1
    rw [zero,norm_zero,norm_one] at norm
    norm_num at norm
  refine ⟨unit,fun y eq=>support y eq,⟨v,⟨support v perp,live⟩,perp⟩,?_⟩
  intro y yr eq z zy w wt
  let sr:=A.leaf_subset_regular yr zy
  let Q:=A.patches z sr
  obtain ⟨r,rp,_,_,local₀⟩:=A.leaf_contains_patch_nbhd yr zy Q
  let H: (Fin 3→ℝ)→L[ℝ]ℝ:=(innerSL ℝ n).comp coordinateToEuclidean
  have fact(q):H q=inner ℝ (coordinateToEuclidean q) n:=by change inner ℝ n _=inner ℝ _ n;exact real_inner_comm _ _
  have ce:H ∘ Q.position=ᶠ[𝓝 0] fun _=>0:=by
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with u hu
    rw [Function.comp_apply,fact]
    exact ((Set.ext_iff.mp (planar y eq yr.2) _).mp (local₀ u hu).1).1
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have deriv:=H.hasFDerivAt.comp 0 (Q.analytic 0 z0).differentiableAt.hasFDerivAt
  have zero:H.comp (fderiv ℝ Q.position 0)=0:=deriv.fderiv.symm.trans (ce.fderiv_eq.trans (hasFDerivAt_const (0:ℝ) (0:ℂ)).fderiv)
  rw [←A.tangentPlane_eq_of_patch sr Q z0 Q.center] at wt
  obtain ⟨u,rfl⟩:=wt
  rw [←fact]
  exact congrArg (fun f:ℂ→L[ℝ]ℝ=>f u) zero
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.flat_plane_of_concentration_leaves
