import TwoAxisHelicoid.PaperNearestDiskPushOffSegment
import TwoAxisHelicoid.TubeNormalCoordinates
import TwoAxisHelicoid.TubeNearestPoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open scoped Topology RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

/-- A nearest point on a compact disk is interior when one point of the disk
is closer than every boundary point. -/
theorem exists_nearest_interior_of_far_boundary
    {φ : ℂ → E3} (cont : ContinuousOn φ (closedBall 0 1)) {q c : E3} {R a : ℝ}
    (qc : dist q c ≤ a) {x : ℂ} (hx : x ∈ closedBall 0 1)
    (initial : dist q (φ x) < R - a)
    (far : ∀ z ∈ sphere (0 : ℂ) 1, R ≤ dist (φ z) c) :
    ∃ z ∈ ball (0 : ℂ) 1, (∀ u ∈ closedBall (0 : ℂ) 1, dist q (φ z) ≤ dist q (φ u)) ∧
      dist q (φ z) < R - a := by
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn ⟨x,hx⟩
    ((continuous_const.dist continuous_id).comp_continuousOn cont)
  have young : dist q (φ z) < R - a := (hmin hx).trans_lt initial
  refine ⟨z,?_,fun u hu => hmin hu,young⟩
  have inClosed : dist z 0 ≤ 1 := hz
  by_contra hb
  have bath : z ∈ sphere (0:ℂ) 1 := le_antisymm inClosed (not_lt.mp hb)
  have bd := far z bath
  have tr := dist_triangle (φ z) q c
  rw [dist_comm (φ z) q] at tr
  linarith

/-- The connecting segment at a nearest interior point is normal to the disk. -/
theorem nearest_disk_connector_normal {φ : ℂ → E3} {z : ℂ} {q : E3}
    (dφ : DifferentiableAt ℝ φ z) (nearest : ∀ᶠ w in 𝓝 z,dist q (φ z)≤dist q (φ w)) :
    ∀ v, ⟪q-φ z,fderiv ℝ φ z v⟫=0 := by
  intro v
  have localMin : IsLocalMin (fun w => ‖φ w-q‖^2) z := by
    filter_upwards [nearest] with w hw
    rw [dist_comm q (φ z),dist_comm q (φ w),dist_eq_norm,dist_eq_norm] at hw
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have zero := localMin.hasFDerivAt_eq_zero (dφ.hasFDerivAt.sub_const q).norm_sq
  have ev := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) zero
  simp only [_root_.zero_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,nsmul_eq_mul] at ev
  rw [← neg_sub,inner_neg_left]
  push_cast at ev
  linarith

/-- Orienting a unit disk normal toward the other mark requires at most changing its sign. -/
theorem nearest_disk_signed_normal {φ N : ℂ → E3} {z : ℂ} {q : E3}
    (dφ : DifferentiableAt ℝ φ z) (rank : Injective (fderiv ℝ φ z))
    (unit : ‖N z‖=1) (tangent : ∀ v,⟪N z,fderiv ℝ φ z v⟫=0)
    (nearest : ∀ᶠ w in 𝓝 z,dist q (φ z)≤dist q (φ w)) :
    q=φ z+dist q (φ z) • N z ∨ q=φ z+dist q (φ z) • (-N z) := by
  let a : ℝ := ⟪N z,q-φ z⟫
  have h : q-φ z=a • N z := tube_frame_parallel rank unit tangent (nearest_disk_connector_normal dφ nearest)
  have hn : dist q (φ z)=|a| := by rw [dist_eq_norm,h,norm_smul,unit,mul_one,Real.norm_eq_abs]
  have hh : q=φ z+a • N z := by rw [←h];abel
  rw [hn]
  by_cases ha : 0≤a
  · exact Or.inl (by rwa [abs_of_nonneg ha])
  · right
    rw [abs_of_neg (lt_of_not_ge ha),neg_smul,smul_neg,neg_neg]
    exact hh

/-- Transversality to the connecting segment persists for every sufficiently
small parallel push-off at its unique intersection. -/
theorem disk_pushoff_transverse_near_zero {φ N : ℂ → E3} {z : ℂ} {q : E3} {d : ℝ}
    (dφ : DifferentiableAt ℝ φ z) (dN : DifferentiableAt ℝ N z)
    (rank : Injective (fderiv ℝ φ z)) (unit : ∀ᶠ y in 𝓝 z,‖N y‖=1)
    (tangent : ∀ v,⟪N z,fderiv ℝ φ z v⟫=0) (direction : q=φ z+d • N z) :
    ∀ᶠ t : ℝ in 𝓝 0,∀ v : ℂ,∀ s : ℝ,
      fderiv ℝ (fun w => φ w + t • N w) z v=s • (q-φ z) → v=0 := by
  let L : ℝ → ℂ →L[ℝ] E3 := fun t => fderiv ℝ φ z+t • fderiv ℝ N z
  have openInj := ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := ℂ) (F := E3)
  have cL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have r0 : Injective (L 0) := by simpa [L] using rank
  filter_upwards [(openInj.preimage cL).mem_nhds r0] with t ht
  change Injective (L t) at ht
  have kin := normalMapDerivative_injective unit.self_of_nhds tangent
    (unit_normal_derivative_orthogonal unit dN) ht
  intro v s he
  have hs := (dφ.hasFDerivAt.add (dN.hasFDerivAt.const_smul t)).fderiv
  change (fderiv ℝ (φ+t • N) z) v=s • (q-φ z) at he
  rw [hs] at he
  have h : fderiv ℝ φ z v+t • fderiv ℝ N z v=(s*d) • N z := by
    simpa [direction,smul_smul] using he
  have e : normalMapDerivative φ N z t (v,0)=normalMapDerivative φ N z t (0,s*d) := by
    simpa [normalMapDerivative_apply] using h
  exact congrArg Prod.fst (kin e)
end
end TwoAxisHelicoid.Paper
