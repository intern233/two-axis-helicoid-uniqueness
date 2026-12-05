import TwoAxisHelicoid.ComplexEndOnePointCharts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology OnePoint

/-- A sufficiently small enclosing disk in a prescribed end chart cuts off an open
relatively compact region on the material core side. Its entire frontier lies on the
given material parametrization, and the core can contain any prescribed compact set. -/
theorem small_coordinate_disks_enclosing_the_puncture_cut_off_relatively_compact_original_open_cores_with_the_given_boundary
    {P M:Type*}[TopologicalSpace P][TopologicalSpace M][T2Space M][LocallyCompactSpace M]
    (j:P≃ₜM)(E:PuncturedComplexEnd M){K:Set P}(ck:IsCompact K):
    ∃δ>0,∀F:ℂ≃ₜℂ,(0:ℂ)∈F '' ball 0 1→F '' closedBall 0 1⊆ball 0 δ→
      ∀g:sphere (0:ℂ) 1→P,(∀z,j (g z)∈E.coord.source ∧ E.coord (j (g z))=F z)→
        ∃Ω:Set P,IsOpen Ω ∧ IsCompact (closure Ω) ∧ K⊆Ω ∧ frontier Ω⊆range g:=by
  let u:P→OnePoint M:=OnePoint.some ∘ j
  have cu:Continuous u:=OnePoint.continuous_coe.comp j.continuous
  have inj:Injective u:=OnePoint.coe_injective.comp j.injective
  let D:=E.filledChart
  have dz:D.symm (0:ℂ)=(∞:OnePoint M):=by change E.filledInverse 0=∞;simp [PuncturedComplexEnd.filledInverse]
  have outside:(∞:OnePoint M)∉u '' K:=by rintro ⟨x,_,h⟩;exact OnePoint.coe_ne_infty (j x) h
  have nb:(D.symm:ℂ→OnePoint M) ⁻¹' (u '' K)ᶜ∈𝓝 0:=by
    have mem:(0:ℂ)∈D.target:=mem_ball_self E.radius_pos
    exact (D.symm.continuousAt mem) ((ck.image cu).isClosed.isOpen_compl.mem_nhds (dz ▸ outside))
  obtain ⟨r,rp,avoid⟩:=Metric.mem_nhds_iff.mp nb
  refine ⟨min r E.radius,lt_min rp E.radius_pos,?_⟩
  intro F enc small g tag
  let B:=F '' closedBall (0:ℂ) 1
  let O:=F '' ball (0:ℂ) 1
  have sub:O⊆B:=image_mono ball_subset_closedBall
  have bt:B⊆D.target:=small.trans (ball_subset_ball (min_le_right _ _))
  let C: Set (OnePoint M):=D.symm '' B
  let U: Set (OnePoint M):=D.symm '' O
  have cC:IsClosed C:=(((isCompact_closedBall (0:ℂ) 1).image F.continuous).image_of_continuousOn (D.continuousOn_invFun.mono bt)).isClosed
  have oU:IsOpen U:=D.isOpen_image_symm_of_subset_target (F.isOpenMap _ isOpen_ball) (sub.trans bt)
  have inf:(∞:OnePoint M)∈U:=⟨0,enc,dz⟩
  let Ω:Set P:=u ⁻¹' Cᶜ
  let B0:Set P:=u ⁻¹' Uᶜ
  have Bc:IsCompact B0:=j.isProperMap.isCompact_preimage ((OnePoint.isOpen_iff_of_mem' inf).mp oU).1
  have cl:closure Ω⊆B0:=closure_minimal (preimage_mono (compl_subset_compl.mpr (image_mono sub))) (oU.isClosed_compl.preimage cu)
  refine ⟨Ω,cC.isOpen_compl.preimage cu,Bc.of_isClosed_subset isClosed_closure cl,?_,?_⟩
  · intro p pk
    rintro ⟨z,zb,ez⟩
    exact (avoid ((small.trans (ball_subset_ball (min_le_left _ _))) zb)) (ez ▸ mem_image_of_mem u pk)
  · intro p hp
    have oo:u p∉U:=cl hp.1
    have cc:u p∈C:=by
      by_contra nope
      exact hp.2 ((cC.isOpen_compl.preimage cu).interior_eq.symm ▸ nope)
    obtain ⟨z,⟨w,wb,rfl⟩,eq⟩:=cc
    have rim:w∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp wb) (le_of_not_gt (fun sm=>oo ⟨_,⟨w,mem_ball_zero_iff.mpr sm,rfl⟩,eq⟩)))
    let t:sphere (0:ℂ) 1:=⟨w,rim⟩
    have id:D.symm (F w)=u (g t):=by
      rw [←show E.coord (j (g t))=F w from (tag t).2]
      change E.filledInverse (E.coord (j (g t)))=(j (g t):OnePoint M)
      simp only [PuncturedComplexEnd.filledInverse,ite_eq_right (E.coord_ne_zero (tag t).1),E.coord.left_inv (tag t).1]
    exact ⟨t,inj (id.symm.trans eq)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.small_coordinate_disks_enclosing_the_puncture_cut_off_relatively_compact_original_open_cores_with_the_given_boundary
