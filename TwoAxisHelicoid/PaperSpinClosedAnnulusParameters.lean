import TwoAxisHelicoid.PaperSpinMorseAnnularCoordinateDomain

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold

def spinMorsePhysicalRing (q:OrientationCircle) (s:ℝ):ℂ:=(spinCylinderPuncturedPlane (q,s)).1

theorem spinMorseRing_norm (q:OrientationCircle) (s:ℝ):‖spinMorsePhysicalRing q s‖=Real.exp s:=spinMorseAnnularOpen_norm (q,s)

theorem spinMorseRing_ispresent (d:ℝ) (z:ℂ):z∈spinMorseAnnularClosed d ↔ ∃(q:OrientationCircle)(s:Icc (-d) d),spinMorsePhysicalRing q s.1=z:=by
  constructor
  · rintro ⟨lo,hi⟩
    have nz:z≠0:=norm_pos_iff.mp ((Real.exp_pos (-d)).trans_le lo)
    let p:=spinCylinderPuncturedPlane.symm ⟨z,nz⟩
    have eq:spinMorsePhysicalRing p.1 p.2=z:=congrArg Subtype.val (spinCylinderPuncturedPlane.apply_symm_apply ⟨z,nz⟩)
    have n:‖z‖=Real.exp p.2:=eq ▸ spinMorseRing_norm p.1 p.2
    exact ⟨p.1,⟨p.2,Real.exp_le_exp.mp (lo.trans_eq n),Real.exp_le_exp.mp (n ▸ hi)⟩,eq⟩
  · rintro ⟨q,s,rfl⟩
    change Real.exp (-d)≤‖spinMorsePhysicalRing q s.1‖ ∧ ‖spinMorsePhysicalRing q s.1‖≤Real.exp d
    rw [spinMorseRing_norm];exact ⟨Real.exp_le_exp.mpr s.2.1,Real.exp_le_exp.mpr s.2.2⟩

theorem spinMorseRing_boundary {d:ℝ} (dp:0<d) (z:ℂ):
    z∈sphere (0:ℂ) (Real.exp (-d)) ∪ sphere (0:ℂ) (Real.exp d) ↔
      ∃(q:OrientationCircle)(s:Icc (-d) d),spinMorsePhysicalRing q s.1=z ∧ |s.1|=d:=by
  have dq:Real.exp (-d)≤Real.exp d:=Real.exp_le_exp.mpr (by linarith)
  simp only [mem_union,mem_sphere,dist_zero_right]
  constructor
  · intro h
    have inRing:z∈spinMorseAnnularClosed d:=by
      change _≤‖z‖ ∧ ‖z‖≤_
      rcases h with h|h
      · exact ⟨h.ge,h.le.trans dq⟩
      · exact ⟨dq.trans h.ge,h.le⟩
    obtain ⟨q,s,rfl⟩:=(spinMorseRing_ispresent d z).mp inRing
    rw [spinMorseRing_norm] at h
    refine ⟨q,s,rfl,?_⟩
    rcases h with h|h
    · rw [Real.exp_injective h,abs_neg,abs_of_pos dp]
    · rw [Real.exp_injective h,abs_of_pos dp]
  · rintro ⟨q,s,rfl,h⟩
    rw [spinMorseRing_norm]
    rcases le_or_gt 0 s.1 with plus|minus
    · right;rw [abs_of_nonneg plus] at h;rw [h]
    · left;rw [abs_of_neg minus] at h
      exact congrArg Real.exp (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseRing_boundary
