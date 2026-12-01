import TwoAxisHelicoid.ChartPunctureDiskHomeomorphism
import TwoAxisHelicoid.OriginalHandleTopology
import TwoAxisHelicoid.OpenPuncturedCoreConnectivity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The two complementary regions of a round curve in a genuine plane
chart of the torus have different topology: a disk and a punctured torus. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Topology Function

theorem round_torus_chart_disk_sides (L : PeriodPair)
    (j : ℂ → PeriodTorus L) (embedding : IsOpenEmbedding j) :
    let C := j '' sphere (0 : ℂ) 1
    let D := j '' ball (0 : ℂ) 1
    let E := (j '' closedBall (0 : ℂ) 1)ᶜ
    IsOpen D ∧ IsOpen E ∧ IsConnected D ∧ IsConnected E ∧
      Disjoint D E ∧ Cᶜ=D∪E ∧ SimplyConnectedSpace D ∧
      ¬SimplyConnectedSpace E ∧ ∀ p∈C, p∈closure D ∧ p∈closure E := by
  let : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
  intro C D E
  let e := (embedding.toOpenPartialHomeomorph j).symm
  have src : e.source=range j := embedding.toOpenPartialHomeomorph_target j
  have tgt : e.target=univ := embedding.toOpenPartialHomeomorph_source j
  have atCenter : j 0∈e.source := by rw [src]; exact mem_range_self 0
  have center : e (j 0)=0 := embedding.toOpenPartialHomeomorph_left_inv j
  have inverse : (e.symm : ℂ → PeriodTorus L)=j := rfl
  obtain ⟨H⟩ := chart_puncture_closed_disk_homeomorphism e atCenter
    (by norm_num : (0 : ℝ)<1) (by rw [tgt]; exact subset_univ _)
  rw [center,inverse] at H
  let tr := Homeomorph.addRight (j 0)
  have move : tr 0=j 0 := zero_add _
  let S := {q : PeriodTorus L | q≠0}
  let T := {q : PeriodTorus L | q≠j 0}
  have image : tr '' S=T := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩ eq
      exact hx (tr.injective (eq.trans move.symm))
    · intro hq
      exact ⟨tr.symm q,fun eq => hq
        ((tr.apply_symm_apply q).symm.trans ((congrArg tr eq).trans move)),tr.apply_symm_apply q⟩
  let P : PuncturedPeriodTorus L ≃ₜ E :=
    ((tr.isEmbedding.homeomorphImage S).trans (Homeomorph.setCongr image)).trans H
  let : PathConnectedSpace (PuncturedPeriodTorus L) := punctured_torus_is_path_connected L
  let : ConnectedSpace E := P.surjective.connectedSpace P.continuous
  let : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0,mem_ball_self (by norm_num)⟩
  let B : ball (0 : ℂ) 1 ≃ₜ D := embedding.isEmbedding.homeomorphImage _
  let : ContractibleSpace D := B.symm.contractibleSpace
  have compact : IsCompact (j '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image embedding.continuous
  refine ⟨embedding.isOpenMap _ isOpen_ball,compact.isClosed.isOpen_compl,
    isConnected_iff_connectedSpace.mpr inferInstance,
    isConnected_iff_connectedSpace.mpr inferInstance,?_,?_,inferInstance,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ he
    exact he ⟨z,ball_subset_closedBall hz,rfl⟩
  · ext p
    constructor
    · intro off
      by_cases closed : p∈j '' closedBall (0 : ℂ) 1
      · obtain ⟨z,hz,rfl⟩ := closed
        have lt : dist z 0<1 := lt_of_le_of_ne hz (fun eq => off ⟨z,eq,rfl⟩)
        exact Or.inl ⟨z,lt,rfl⟩
      · exact Or.inr closed
    · rintro (⟨z,hz,rfl⟩|outside) ⟨w,hw,eq⟩
      · have wz : w=z := embedding.injective eq
        rw [wz] at hw
        exact hz.ne hw
      · exact outside ⟨w,sphere_subset_closedBall hw,eq⟩
  · intro simply
    exact punctured_period_torus_not_simply_connected L
      (P.toHomotopyEquiv.simplyConnectedSpace_iff.mpr simply)
  · rintro p ⟨z,hz,rfl⟩
    constructor
    · apply image_closure_subset_closure_image embedding.continuous
      refine ⟨z,?_,rfl⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact sphere_subset_closedBall hz
    · have frontier : z∈frontier (closedBall (0 : ℂ) 1) := by
        rw [frontier_closedBall (0 : ℂ) one_ne_zero]
        exact hz
      rw [frontier_eq_closure_inter_closure] at frontier
      have inside : j '' (closedBall (0 : ℂ) 1)ᶜ⊆E := by
        rintro _ ⟨w,hw,rfl⟩ ⟨v,hv,eq⟩
        exact hw (embedding.injective eq ▸ hv)
      exact closure_mono inside
        (image_closure_subset_closure_image embedding.continuous ⟨z,frontier.2,rfl⟩)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.round_torus_chart_disk_sides
