import TwoAxisHelicoid.PaperSpinBeltramiFamilySmoothGerm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology

variable {P : Type*} [TopologicalSpace P] (w : P → ℂ ≃ₜ ℂ)

def spinCenteredPlaneChart (t : P) : ℂ ≃ₜ ℂ :=
  (w t).trans (Homeomorph.subRight (w t 0))

omit [TopologicalSpace P] in
theorem spinCenteredPlaneChart_zero (t : P) : spinCenteredPlaneChart w t 0 = 0 := sub_self _

theorem spinCenteredPlaneChart_joint (h : Continuous (fun v : P × ℂ => w v.1 v.2)) :
    Continuous (fun v : P × ℂ => spinCenteredPlaneChart w v.1 v.2) := by
  have h0 : Continuous (fun t : P => w t 0) := h.comp (continuous_id.prodMk continuous_const)
  exact h.sub (h0.comp continuous_fst)

theorem spinCenteredPlaneChart_inverse_joint (h : Continuous (fun v : P × ℂ => w v.1 v.2))
    (hi : Continuous (fun v : P × ℂ => (w v.1).symm v.2)) :
    Continuous (fun v : P × ℂ => (spinCenteredPlaneChart w v.1).symm v.2) := by
  have h0 : Continuous (fun t : P => w t 0) := h.comp (continuous_id.prodMk continuous_const)
  exact hi.comp (continuous_fst.prodMk (continuous_snd.add (h0.comp continuous_fst)))

omit [TopologicalSpace P] in
theorem spinCenteredPlaneChart_hasFDerivAt {t : P} {z : ℂ} {L : SpinPlaneEnd}
    (h : HasFDerivAt (w t) L z) : HasFDerivAt (spinCenteredPlaneChart w t) L z :=
  h.sub_const _

attribute [local irreducible] spinCenteredPlaneChart

/-- Fixed target disk and smaller compact core, both valid for all parameters in a
neighborhood. A fixed open neighborhood of the physical center maps into the core. -/
theorem spinFamily_uniformCoordinateDisk (p : P) (O : Set ℂ) (hO : IsOpen O) (h0 : 0∈O)
    (h : Continuous (fun v : P × ℂ => w v.1 v.2)) (hi : Continuous (fun v : P × ℂ => (w v.1).symm v.2)) :
    ∃ (T : Set P) (V : Set ℂ) (r : ℝ), IsOpen T ∧ p∈T ∧ IsOpen V ∧ 0∈V ∧ 0<r ∧
      (∀ t∈T,∀ z∈V,spinCenteredPlaneChart w t z ∈ ball 0 r) ∧
      ∀ t∈T,∀ z∈closedBall 0 (2*r),(spinCenteredPlaneChart w t).symm z ∈ O := by
  let e := spinCenteredPlaneChart w
  have origin : (e p).symm 0 = 0 := (e p).injective (by rw [Homeomorph.apply_symm_apply]; exact (spinCenteredPlaneChart_zero w p).symm)
  have hx : (p,(0:ℂ)) ∈ (fun v : P × ℂ => (e v.1).symm v.2) ⁻¹' O := by change (e p).symm 0∈O; rwa [origin]
  have hsrc := (hO.preimage (spinCenteredPlaneChart_inverse_joint w h hi)).mem_nhds hx
  obtain ⟨T,B,hT,ht,hB,hb,hs⟩ := (mem_nhds_prod_iff' (x:=p) (y:=(0:ℂ))).mp hsrc
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hb)
  let r := R/2
  have hr : 0<r := half_pos hR
  have hball : (p,(0:ℂ))∈ (fun v : P × ℂ=>e v.1 v.2) ⁻¹' ball 0 r := by
    change e p 0 ∈ ball 0 r
    rw [show e p 0=0 from spinCenteredPlaneChart_zero w p]
    exact mem_ball_self hr
  have him := (isOpen_ball.preimage (spinCenteredPlaneChart_joint w h)).mem_nhds hball
  obtain ⟨T',V,hT',ht',hV,hv,hs'⟩ := (mem_nhds_prod_iff' (x:=p) (y:=(0:ℂ))).mp him
  refine ⟨T∩T',V,r,hT.inter hT',⟨ht,ht'⟩,hV,hv,hr,fun t ht0 z hz=>hs' (a:=(t,z)) ⟨ht0.2,hz⟩,?_⟩
  intro t ht0 z hz
  have h2r : 2*r=R := by dsimp [r]; ring
  rw [h2r] at hz
  exact hs (a:=(t,z)) ⟨ht0.1,hsub hz⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFamily_uniformCoordinateDisk
