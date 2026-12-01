import TwoAxisHelicoid.AntiholomorphicMarkingTransport
import TwoAxisHelicoid.TorusScalingBiholomorphic
import TwoAxisHelicoid.TorusTwoReflections
import TwoAxisHelicoid.CompactGenusOneUniformizationInput
import TwoAxisHelicoid.ProvedPlaneUniformization

/-! Construct the normalized rhombic marking of the GIVEN complex
compact torus and the GIVEN two actual commuting antiholomorphic
reflections, with no uniformization or affine-lift input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2200000

theorem paper_rhombic_marking_exists {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ,ℂ) ω Y]
    (L₀ : PeriodPair) (top : Y ≃ₜ PeriodTorus L₀) (E : Y)
    (f g : Y ≃ₜ Y) (af : AntiholomorphicInSurfaceCharts f)
    (ag : AntiholomorphicInSurfaceCharts g) (fixF : f E=E) (fixG : g E=E)
    (invF : Function.Involutive f) (invG : Function.Involutive g)
    (comm : ∀ x,f (g x)=g (f x)) (ne : (f:Y→Y)≠g)
    (connected : IsPreconnected {x | f x=x}) :
    ∃ (t : ℝ) (ht : 0<t) (J : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht)),
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm ∧
      J E=0 ∧ (∀ x,J (f x)=rhombicHorizontalReflection ht (J x)) ∧
      (∀ x,J (g x)=rhombicVerticalReflection ht (J x)) := by
  obtain ⟨L,H,H0,hol,inv⟩ := compact_uniformization_mark_point
    (compact_genus_one_uniformization_of_plane_dichotomy top topological_plane_uniformization_proved) E
  let F:=H.symm.trans (f.trans H)
  let G:=H.symm.trans (g.trans H)
  have aF : TorusAntiholomorphic L L F :=
    (af.biholomorphic_conjugate H hol inv).torusAntiholomorphic F.continuous
  have aG : TorusAntiholomorphic L L G :=
    (ag.biholomorphic_conjugate H hol inv).torusAntiholomorphic G.continuous
  have F0 : F 0=0 := by
    change H (f (H.symm 0))=0
    rw [← H0,H.symm_apply_apply,fixF]
  have G0 : G 0=0 := by
    change H (g (H.symm 0))=0
    rw [← H0,H.symm_apply_apply,fixG]
  have iF : Function.Involutive F := by
    intro q
    change H (f (H.symm (H (f (H.symm q)))) )=q
    rw [H.symm_apply_apply,invF,H.apply_symm_apply]
  have iG : Function.Involutive G := by
    intro q
    change H (g (H.symm (H (g (H.symm q)))) )=q
    rw [H.symm_apply_apply,invG,H.apply_symm_apply]
  have com : Function.Commute F G := by
    intro q
    change H (f (H.symm (H (g (H.symm q)))))=H (g (H.symm (H (f (H.symm q)))))
    rw [H.symm_apply_apply,H.symm_apply_apply,comm]
  have neq : (F:PeriodTorus L→PeriodTorus L)≠G := by
    intro eq
    apply ne
    funext x
    apply H.injective
    have h:=congrFun eq (H x)
    change H (f (H.symm (H x)))=H (g (H.symm (H x))) at h
    simpa only [H.symm_apply_apply] using h
  have seteq : H '' {x | f x=x}={q | F q=q} := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      change H (f (H.symm (H x)))=H x
      rw [H.symm_apply_apply,hx]
    · intro h
      refine ⟨H.symm q,?_,H.apply_symm_apply q⟩
      apply H.injective
      exact h.trans (H.apply_symm_apply q).symm
  have conn : IsPreconnected {q | F q=q} := seteq ▸ connected.image H H.continuous.continuousOn
  obtain ⟨c,t,hc,ht,hp,refF,refG⟩ :=
    torus_two_reflections_rhombic_normalization L aF aG F0 G0 iF iG com neq conn
  let K:=periodTorusScalingHomeomorph L (rhombicPeriodPair t ht) c hc hp
  have kh:=periodTorusScalingHomeomorph_biholomorphic L (rhombicPeriodPair t ht) c hc hp
  refine ⟨t,ht,H.trans K,kh.1.comp hol,inv.comp kh.2,?_,?_,?_⟩
  · change K (H E)=0
    rw [H0]
    change periodTorusProjection (rhombicPeriodPair t ht) (c*0)=0
    rw [mul_zero]
    rfl
  · intro x
    change K (H (f x))=rhombicHorizontalReflection ht (K (H x))
    have h:=refF (H x)
    change K (H (f (H.symm (H x))))=rhombicHorizontalReflection ht (K (H x)) at h
    simpa only [H.symm_apply_apply] using h
  · intro x
    change K (H (g x))=rhombicVerticalReflection ht (K (H x))
    have h:=refG (H x)
    change K (H (g (H.symm (H x))))=rhombicVerticalReflection ht (K (H x)) at h
    simpa only [H.symm_apply_apply] using h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_rhombic_marking_exists
