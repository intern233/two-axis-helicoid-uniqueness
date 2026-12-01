import TwoAxisHelicoid.CatenoidCriticalSectorSigns
import TwoAxisHelicoid.AlternatingContactFourRays
import TwoAxisHelicoid.AlternatingRaysSeparation
import TwoAxisHelicoid.RadialComponentAccumulation
import TwoAxisHelicoid.RadialSublevelPath

namespace TwoAxisHelicoid
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- The critical contact with an actual comparison catenoid produces
two distinct global sublevel components, both accumulating at the
contact point. The local scalar is identified with the global scalar
on a genuine coordinate neighborhood, not only through its zero set. -/
theorem catenoid_critical_contact_separates_global_sublevel
    {f : Schoenflies.Plane → ℝ} (continuousF : Continuous f)
    (boundaryMaximum : ∀ C : Set Schoenflies.Plane,
      Schoenflies.IsJordanCurve C → (∀ q∈C, f q≤0) →
        ∀ q∈Schoenflies.inside C, f q≤0)
    (e : OpenPartialHomeomorph ℂ Schoenflies.Plane) {z : ℂ}
    (source : z∈e.source) {X : ℂ → Fin 3 → ℝ}
    (hx : ∀ᶠ w in 𝓝 z,
      (∀ j, HarmonicAt (fun u => X u j) w) ∧ ConformalCoordinateDerivatives X w)
    (regular : Function.Injective (fderiv ℝ X z)) (inside : X z∈CatenoidThinCone)
    (critical : fderiv ℝ (catenoidLeafScale ∘ X) z=0)
    (nontrivial : ¬ (fun w => catenoidLeafScale (X w)) =ᶠ[𝓝 z]
      fun _ => catenoidLeafScale (X z))
    (identity : ∀ᶠ w in 𝓝 z,
      f (e w)=catenoidLeafScale (X w)-catenoidLeafScale (X z)) :
    ∃ a b : Schoenflies.Plane, f a<0 ∧ f b<0 ∧
      connectedComponentIn {q | f q<0} a≠connectedComponentIn {q | f q<0} b ∧
      e z∈closure (connectedComponentIn {q | f q<0} a) ∧
      e z∈closure (connectedComponentIn {q | f q<0} b) ∧
      JoinedIn {q | f q≤0} (e z) a ∧ JoinedIn {q | f q≤0} (e z) b := by
  obtain ⟨n,C,orientation,R,n2,_,orient,Rp,rays⟩ :=
    catenoid_critical_alternating_sector_rays hx regular inside critical nontrivial
  obtain ⟨α,β,θ,φ,ordered,width,theta,phi,negativeA,positiveT,negativeB,positiveP⟩ :=
    alternating_contact_four_rays (f := fun w => catenoidLeafScale (X w)-catenoidLeafScale (X z))
      (x := z) (C := C) (R := R) n2 orient (by simpa only [complexRadialPoint] using rays)
  have near := identity.and (e.open_source.mem_nhds source)
  obtain ⟨d,dp,small⟩ := Metric.mem_nhds_iff.mp near
  let ρ := min R d/2
  have ρp : 0<ρ := half_pos (lt_min Rp dp)
  have ρmin : ρ<min R d := half_lt_self (lt_min Rp dp)
  have ρR : ρ<R := ρmin.trans_le (min_le_left _ _)
  have ρd : ρ<d := ρmin.trans_le (min_le_right _ _)
  have contained : closedBall z ρ⊆e.source := by
    intro w hw
    exact (small ((mem_closedBall.mp hw).trans_lt ρd)).2
  have actual (ψ t : ℝ) (ht : t∈Ioo 0 ρ) :
      f (e (complexRadialPoint z t ψ))=
        catenoidLeafScale (X (complexRadialPoint z t ψ))-catenoidLeafScale (X z) := by
    apply (small _).1
    rw [Metric.mem_ball,complexRadialPoint_distance,abs_of_pos ht.1]
    exact ht.2.trans ρd
  have radius {t : ℝ} (ht : t∈Ioo 0 ρ) : t∈Ioo 0 R := ⟨ht.1,ht.2.trans ρR⟩
  have na : ∀ t∈Ioo 0 ρ, f (e (complexRadialPoint z t α))<0 := by
    intro t ht; rw [actual α t ht]; exact negativeA t (radius ht)
  have nb : ∀ t∈Ioo 0 ρ, f (e (complexRadialPoint z t β))<0 := by
    intro t ht; rw [actual β t ht]; exact negativeB t (radius ht)
  have pt : ∀ t∈Ioo 0 ρ, 0<f (e (complexRadialPoint z t θ)) := by
    intro t ht; rw [actual θ t ht]; exact positiveT t (radius ht)
  have pp : ∀ t∈Ioo 0 ρ, 0<f (e (complexRadialPoint z t φ)) := by
    intro t ht; rw [actual φ t ht]; exact positiveP t (radius ht)
  have zero : f (e z)=0 := by simpa only [sub_self] using identity.self_of_nhds
  have mid : ρ/2∈Ioo 0 ρ := ⟨half_pos ρp,half_lt_self ρp⟩
  have access (ψ : ℝ) (negative : ∀ t∈Ioo 0 ρ, f (e (complexRadialPoint z t ψ))<0) :
      JoinedIn {q | f q≤0} (e z) (e (complexRadialPoint z (ρ/2) ψ)) := by
    apply chart_radial_sublevel_path e mid.1
      ((closedBall_subset_closedBall mid.2.le).trans contained)
    intro t ht
    by_cases atCenter : t=0
    · simp only [atCenter,complexRadialPoint_zero,zero,le_refl]
    · exact (negative t ⟨lt_of_le_of_ne ht.1 (fun equal => atCenter equal.symm),
        ht.2.trans_lt mid.2⟩).le
  refine ⟨e (complexRadialPoint z (ρ/2) α),e (complexRadialPoint z (ρ/2) β),
    na _ mid,nb _ mid,?_,?_,?_,access α na,access β nb⟩
  · exact alternating_rays_distinct_negative_components continuousF e ρp contained
      ordered width theta phi zero na pt nb pp boundaryMaximum
  · exact negative_radial_component_accumulates e ρp contained mid na
  · exact negative_radial_component_accumulates e ρp contained mid nb

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoid_critical_contact_separates_global_sublevel
