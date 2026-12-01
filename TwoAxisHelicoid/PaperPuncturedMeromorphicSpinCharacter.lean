import TwoAxisHelicoid.PaperMeromorphicSquareConnected
import TwoAxisHelicoid.PeriodTorusTopology

/-! Same-square meromorphic sections identify the actual multiplier character
on the punctured torus. Essential singularities at the removed point are
allowed: meromorphicity is only required on the lattice complement. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
set_option maxHeartbeats 1600000

private theorem translate_nhdsNE (z a : ℂ) :
    Tendsto (fun w : ℂ => w+a) (𝓝[≠] z) (𝓝[≠] (z+a)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (continuous_add_const a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simpa only [mem_compl_iff,mem_singleton_iff,add_left_inj] using hw

theorem punctured_meromorphic_same_square_character (L : PeriodPair)
    (χ ψ : L.lattice →+ ZMod 2) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f L.latticeᶜ) (hg : MeromorphicOn g L.latticeᶜ)
    (hfχ : ∀ z∉L.lattice,∀ ν : L.lattice,f (z+ν)=paritySign (χ ν)*f z)
    (hgψ : ∀ z∉L.lattice,∀ ν : L.lattice,g (z+ν)=paritySign (ψ ν)*g z)
    (hfn : ∃ z∉L.lattice,meromorphicOrderAt f z≠⊤)
    (hsq : ∀ z∉L.lattice,f z^2=g z^2) : χ=ψ := by
  have hU : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsConnected ((L.lattice : Set ℂ)ᶜ) :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X:=L.lattice))
  have hsqg : ∀ z∈(L.lattice : Set ℂ)ᶜ,
      (fun w => f w^2)=ᶠ[𝓝[≠] z] fun w => g w^2 := by
    intro z hz
    filter_upwards [(show ∀ᶠ w in 𝓝 z,w∈(L.lattice : Set ℂ)ᶜ from hU.mem_nhds hz).filter_mono nhdsWithin_le_nhds]
      with w hw
    exact hsq w hw
  obtain ⟨ε,hε,he⟩ := meromorphic_same_square_connected_sign hU hc.isPreconnected hf hg hfn hsqg
  have hεn : ε≠0 := by intro hz;rw [hz] at hε;norm_num at hε
  obtain ⟨z,hz,hfz⟩ := hfn
  ext ν
  have hzν : z+ν.1∉L.lattice := by
    intro h
    apply hz
    convert L.lattice.sub_mem h ν.property using 1
    simp
  have hnear : ∀ᶠ w in 𝓝[≠] z,
      ε*(paritySign (χ ν)*f w)=paritySign (ψ ν)*(ε*f w) ∧ f w≠0 := by
    filter_upwards [he z hz,(translate_nhdsNE z ν.1).eventually (he (z+ν.1) hzν),
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf z hz)).mp hfz,
      (show ∀ᶠ w in 𝓝 z,w∈(L.lattice : Set ℂ)ᶜ from hU.mem_nhds hz).filter_mono nhdsWithin_le_nhds]
      with w hw hwν hfnw hwU
    refine ⟨?_,hfnw⟩
    change ε*f (w+ν.1)=g (w+ν.1) at hwν
    rw [hfχ w hwU ν,hgψ w hwU ν,← hw] at hwν
    exact hwν
  obtain ⟨w,hw,hfw⟩ := hnear.exists
  have hsign : paritySign (χ ν)=paritySign (ψ ν) := by
    apply mul_right_cancel₀ (mul_ne_zero hεn hfw)
    linear_combination hw
  rcases zmod_two_cases (χ ν) with hχ | hχ <;>
    rcases zmod_two_cases (ψ ν) with hψ | hψ
  · rw [hχ,hψ]
  · norm_num [hχ,hψ,paritySign_zero,paritySign_one] at hsign
  · norm_num [hχ,hψ,paritySign_zero,paritySign_one] at hsign
  · rw [hχ,hψ]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_meromorphic_same_square_character
