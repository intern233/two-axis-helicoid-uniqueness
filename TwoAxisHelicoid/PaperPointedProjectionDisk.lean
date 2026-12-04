import TwoAxisHelicoid.PaperCompactNeighborhoodProjectionInverse
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

/-- A continuous inverse to the projection on a disk, with assigned lift at its center. -/
structure PointedProjectionDisk {X : Type*} [TopologicalSpace X] (F : X → ℂ) (p : X) (r : ℝ) where
  lift : ℂ → X
  continuousOn : ContinuousOn lift (ball (F p) r)
  right_inv : ∀ z ∈ ball (F p) r, F (lift z) = z
  center : lift (F p) = p

namespace PointedProjectionDisk
variable {X : Type*} [TopologicalSpace X] {F : X → ℂ} {p : X}

def restrict {s r : ℝ} (h : s ≤ r) (L : PointedProjectionDisk F p r) : PointedProjectionDisk F p s :=
  ⟨L.lift,L.continuousOn.mono (ball_subset_ball h),fun z hz => L.right_inv z (ball_subset_ball h hz),L.center⟩

theorem agree [T2Space X] (hf : IsLocalHomeomorph F)
    {s r : ℝ} (L : PointedProjectionDisk F p s) (K : PointedProjectionDisk F p r)
    (hs : 0 < s) (le : s ≤ r) : EqOn L.lift K.lift (ball (F p) s) := by
  exact (T2Space.isSeparatedMap F).eqOn_of_comp_eqOn hf.isLocallyInjective
    isPreconnected_ball L.continuousOn (K.continuousOn.mono (ball_subset_ball le))
    (fun z hz => (L.right_inv z hz).trans (K.right_inv z (ball_subset_ball le hz)).symm)
    (mem_ball_self hs) (L.center.trans K.center.symm)

theorem exists_small (hf : IsLocalHomeomorph F) (p : X) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (PointedProjectionDisk F p r) := by
  obtain ⟨e,he,fe⟩ := hf p
  obtain ⟨r,hr,er⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source he))
  subst F
  exact ⟨r,hr,⟨e.symm,e.continuousOn_invFun.mono er,fun z hz => e.right_inv (er hz),e.left_inv he⟩⟩

/-- An actual continuous inverse on the closed disk always extends to an open
disk of strictly greater radius. Compactness prevents different inverse charts
on the boundary from disagreeing. -/
theorem enlarge_closed (hf : IsLocalHomeomorph F) {r : ℝ} (hr : 0 ≤ r)
    (g : ℂ → X) (cg : ContinuousOn g (closedBall (F p) r))
    (right : ∀ z ∈ closedBall (F p) r, F (g z) = z) (center : g (F p) = p) :
    ∃ s : ℝ, r < s ∧ ∃ L : PointedProjectionDisk F p s, EqOn L.lift g (closedBall (F p) r) := by
  let _ : Nonempty X := ⟨p⟩
  let K := g '' closedBall (F p) r
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn cg
  have inj : InjOn F K := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ eq
    rw [right z hz,right w hw] at eq
    exact congrArg g eq
  obtain ⟨e,fe,ke,_⟩ := compact_patch_has_single_inverse_chart hf.continuous isOpen_univ
    hf.isLocalHomeomorphOn hk (subset_univ K) inj
  have incl : closedBall (F p) r ⊆ e.target := by
    intro z hz
    have h := e.map_source (ke ⟨z,hz,rfl⟩)
    simpa only [fe,right z hz] using h
  obtain ⟨δ,dp,sub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open e.open_target incl
  rw [cthickening_closedBall dp.le hr] at sub
  have ag : EqOn e.symm g (closedBall (F p) r) := by
    intro z hz
    have l := e.left_inv (ke ⟨z,hz,rfl⟩)
    simpa only [fe,right z hz] using l
  refine ⟨δ+r,by linarith,⟨e.symm,e.continuousOn_invFun.mono (ball_subset_closedBall.trans sub),?_,
    (ag (mem_closedBall_self hr)).trans center⟩,ag⟩
  intro z hz
  simpa only [← fe] using e.right_inv (sub (ball_subset_closedBall hz))

end PointedProjectionDisk
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PointedProjectionDisk.agree
#print axioms TwoAxisHelicoid.Paper.PointedProjectionDisk.enlarge_closed
