import TwoAxisHelicoid.PaperSheetHeightInjectivity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology
open scoped Topology

/-- A real complex-height map on a closed log half-plane is globally
injective as soon as its strictly increasing angular real-height
profiles are onto and the interior complex map is locally open.
The coordinate is permitted to be critical a priori. -/
theorem log_height_injective_from_open_profiles (W : ℂ → ℂ) (A : ℝ)
    (cw : ContinuousOn W {z:ℂ | A≤z.re})
    (op : ∀ z:ℂ, A<z.re → 𝓝 (W z) ≤ Filter.map W (𝓝 z))
    (mono : ∀ x:ℝ,A≤x → StrictMono (fun t:ℝ => (W ⟨x,t⟩).re))
    (onto : ∀ x:ℝ,A≤x → Surjective (fun t:ℝ => (W ⟨x,t⟩).re)) :
    InjOn W {z:ℂ | A≤z.re} := by
  let P := Complex.equivRealProdCLM.symm
  let F := W ∘ P
  have sep (a b t v:ℝ) (ha:A≤a) (ab:a<b) : F (a,t)≠F (b,v) := by
    have cont : ContinuousOn F (Icc a b ×ˢ univ) :=
      cw.comp P.continuous.continuousOn (fun z hz => ha.trans hz.1.1)
    let V := {z:ℂ | a<z.re ∧ z.re<b}
    have vo : IsOpen V := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have openW : IsOpen (W '' V) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨z,hz,rfl⟩
      apply op z (ha.trans_lt hz.1)
      exact mem_map.mpr (mem_of_superset (vo.mem_nhds hz) (fun w hw => ⟨w,hw,rfl⟩))
    have equal : F '' (Ioo a b ×ˢ univ)=W '' V := by
      apply Subset.antisymm
      · rintro _ ⟨p,h,rfl⟩
        exact ⟨P p,h.1,rfl⟩
      · rintro _ ⟨z,h,rfl⟩
        exact ⟨(z.re,z.im),⟨h,mem_univ _⟩,rfl⟩
    exact open_complex_height_separates_log_radii ab F cont
      (fun r hr => mono r (ha.trans hr.1)) (fun r hr => onto r (ha.trans hr.1)) (equal ▸ openW) t v
  intro x hx y hy eq
  rcases lt_trichotomy x.re y.re with less|same|more
  · exact (sep _ _ _ _ hx less eq).elim
  · apply Complex.ext same
    apply (mono y.re hy).injective
    have eqx : (⟨y.re,x.im⟩:ℂ)=x := Complex.ext same.symm rfl
    change (W ⟨y.re,x.im⟩).re=(W y).re
    rw [eqx]
    exact congrArg Complex.re eq
  · exact (sep _ _ _ _ hy more eq.symm).elim

end TwoAxisHelicoid.Paper
