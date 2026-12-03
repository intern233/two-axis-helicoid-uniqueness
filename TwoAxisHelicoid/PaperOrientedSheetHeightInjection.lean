import TwoAxisHelicoid.PaperLogHeightInjection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology
open scoped Topology

/-- Both orientations of a strict spiral give injectivity of the same
complex height on the closed half-plane. -/
theorem log_height_injective_for_either_spiral (W : ℂ → ℂ) (A : ℝ)
    (cw : ContinuousOn W {z:ℂ | A≤z.re})
    (op : ∀ z:ℂ, A<z.re → 𝓝 (W z) ≤ Filter.map W (𝓝 z))
    (order : (∀ x:ℝ,A≤x → StrictMono (fun t:ℝ => (W ⟨x,t⟩).re)) ∨
      (∀ x:ℝ,A≤x → StrictAnti (fun t:ℝ => (W ⟨x,t⟩).re)))
    (onto : ∀ x:ℝ,A≤x → Surjective (fun t:ℝ => (W ⟨x,t⟩).re)) :
    InjOn W {z:ℂ | A≤z.re} := by
  rcases order with up|down
  · exact log_height_injective_from_open_profiles W A cw op up onto
  let F := fun z => -W z
  have openF (z:ℂ) (hz:A<z.re) : 𝓝 (F z) ≤ map F (𝓝 z) := by
    have k := (Homeomorph.neg ℂ).map_nhds_eq (W z)
    calc
      𝓝 (F z) = map (fun w:ℂ => -w) (𝓝 (W z)) := k.symm
      _ ≤ map (fun w:ℂ => -w) (map W (𝓝 z)) := Filter.map_mono (op z hz)
      _ = _ := Filter.map_map
  have ordered (x:ℝ) (hx:A≤x) : StrictMono (fun t:ℝ => (F ⟨x,t⟩).re) :=
    fun _ _ h => neg_lt_neg (down x hx h)
  have rangeF (x:ℝ) (hx:A≤x) : Surjective (fun t:ℝ => (F ⟨x,t⟩).re) := by
    intro h
    obtain ⟨t,ht⟩ := onto x hx (-h)
    change (W ⟨x,t⟩).re = -h at ht
    exact ⟨t,by change -(W ⟨x,t⟩).re=h; rw [ht,neg_neg]⟩
  have inj := log_height_injective_from_open_profiles F A cw.neg openF ordered rangeF
  exact fun x hx y hy eq => inj hx hy (congrArg Neg.neg eq)

end TwoAxisHelicoid.Paper
