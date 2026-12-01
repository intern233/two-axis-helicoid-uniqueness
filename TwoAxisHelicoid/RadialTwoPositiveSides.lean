import TwoAxisHelicoid.ComplexRadialArms
import TwoAxisHelicoid.TwoPositiveSidesGerm
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace TwoAxisHelicoid
open Complex Set Filter Metric Topology
open scoped Topology

/-- Two rays split a small punctured disk into two connected angular
sectors. A positive ray strictly inside each sector supplies the full
local two-side condition needed by the Jordan argument. -/
theorem radial_arms_two_positive_sides {f : ℂ → ℝ} {x : ℂ}
    {α β θ φ R : ℝ} (positive : 0<R) (ordered : α<β) (width : β<α+2*Real.pi)
    (theta : θ∈Ioo α β) (phi : φ∈Ioo β (α+2*Real.pi))
    (positiveTheta : ∀ r∈Ioo 0 R, 0<f (complexRadialPoint x r θ))
    (positivePhi : ∀ r∈Ioo 0 R, 0<f (complexRadialPoint x r φ)) :
    TwoPositiveSidesAt f (complexRadialArm x α R∪complexRadialArm x β R) x := by
  intro W wn
  obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp wn
  let ε := min d R
  have ep : 0<ε := lt_min dp positive
  let point := fun p : ℝ×ℝ => complexRadialPoint x p.1 p.2
  let A := point '' (Ioo 0 ε ×ˢ Ioo α β)
  let B := point '' (Ioo 0 ε ×ˢ Ioo β (α+2*Real.pi))
  have continuousPoint : Continuous point := continuous_const.add
    (continuous_fst.smul ((continuous_circleMap 0 1).comp continuous_snd))
  have smallRadius {r : ℝ} (hr : r∈Ioo 0 ε) : r∈Ioo 0 R :=
    ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
  have inside {r ψ : ℝ} (hr : r∈Ioo 0 ε) : complexRadialPoint x r ψ∈W := by
    apply near
    rw [Metric.mem_ball,complexRadialPoint_distance,abs_of_pos hr.1]
    exact hr.2.trans_le (min_le_left _ _)
  have off {r ψ : ℝ} (hr : r∈Ioo 0 ε)
      (hψ : ψ∈Ioo α (α+2*Real.pi)) (notBeta : ψ≠β) :
      complexRadialPoint x r ψ∉complexRadialArm x α R∪complexRadialArm x β R := by
    rintro (⟨s,hs,equal⟩ | ⟨s,hs,equal⟩)
    · have angular := complex_radial_angle_of_equal hr.1 hs.1
        ⟨hψ.1.le,hψ.2⟩ ⟨le_rfl,by linarith [Real.pi_pos]⟩ equal.symm
      exact hψ.1.ne' angular
    · have angular := complex_radial_angle_of_equal hr.1 hs.1
        ⟨hψ.1.le,hψ.2⟩ ⟨ordered.le,width⟩ equal.symm
      exact notBeta angular
  have sidesInside : A∪B⊆W\(complexRadialArm x α R∪complexRadialArm x β R) := by
    rintro q (⟨⟨r,ψ⟩,⟨hr,hψ⟩,rfl⟩ | ⟨⟨r,ψ⟩,⟨hr,hψ⟩,rfl⟩)
    · exact ⟨inside hr,off hr ⟨hψ.1,hψ.2.trans width⟩ hψ.2.ne⟩
    · exact ⟨inside hr,off hr ⟨ordered.trans hψ.1,hψ.2⟩ hψ.1.ne'⟩
  have covering : ball x ε\(complexRadialArm x α R∪complexRadialArm x β R)⊆A∪B := by
    intro q hq
    have qne : q≠x := by
      intro same
      apply hq.2
      left
      exact ⟨0,⟨le_rfl,positive.le⟩,(complexRadialPoint_zero x α).trans same.symm⟩
    let r := dist q x
    have rp : 0<r := dist_pos.mpr qne
    have rr : r<ε := hq.1
    have rR : r≤R := rr.le.trans (min_le_right _ _)
    obtain ⟨ψ,hψ,equal⟩ := complex_point_at_radial_angle x q α
    have before : ψ<α+2*Real.pi := by
      apply lt_of_le_of_ne hψ.2
      intro endpoint
      apply hq.2
      left
      refine ⟨r,⟨rp.le,rR⟩,?_⟩
      rw [equal,endpoint,complexRadialPoint_periodic]
    have notBeta : ψ≠β := by
      intro beta
      apply hq.2
      right
      exact ⟨r,⟨rp.le,rR⟩,by simpa only [beta] using equal.symm⟩
    rcases lt_or_gt_of_ne notBeta with beforeBeta | afterBeta
    · exact Or.inl ⟨(r,ψ),⟨⟨rp,rr⟩,hψ.1,beforeBeta⟩,equal.symm⟩
    · exact Or.inr ⟨(r,ψ),⟨⟨rp,rr⟩,afterBeta,before⟩,equal.symm⟩
  refine ⟨ball x ε,ball_mem_nhds x ep,A,B,covering,sidesInside,
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image point continuousPoint.continuousOn,
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image point continuousPoint.continuousOn,?_,?_⟩
  · have radius : ε/2∈Ioo 0 ε := ⟨by positivity,by linarith⟩
    exact ⟨complexRadialPoint x (ε/2) θ,⟨(ε/2,θ),⟨radius,theta⟩,rfl⟩,
      positiveTheta _ (smallRadius radius)⟩
  · have radius : ε/2∈Ioo 0 ε := ⟨by positivity,by linarith⟩
    exact ⟨complexRadialPoint x (ε/2) φ,⟨(ε/2,φ),⟨radius,phi⟩,rfl⟩,
      positivePhi _ (smallRadius radius)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_arms_two_positive_sides
