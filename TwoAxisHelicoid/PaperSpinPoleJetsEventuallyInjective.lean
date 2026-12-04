import TwoAxisHelicoid.PaperSpinJetCoordinateVanishing

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y)
variable [T1Space Y] [PreconnectedSpace Y] [CompactSpace Y]
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)

include hμ
/-- On every compact connected spin curve, a single threshold works for all
larger pole bounds: the full Laurent map is then injective. This removes
H⁰(S(-np)) geometrically using one-point holomorphic jets, for arbitrary genus. -/
theorem boundedSpinPoleJets_eventually_injective
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (hu : letI := A.fb; letI := A.vb; letI := A.ha
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p) :
    ∃ N : ℕ,∀ n ≥ N,Function.Injective (boundedSpinPoleJetLinear E μ A p d u n nonzero) := by
  obtain ⟨N,sep⟩ := surfaceOriginalSpinH0_onePointJets_injective E μ hμ A p
  refine ⟨N,fun n le => LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.2 ?_)⟩
  intro s zero
  let H := surfaceOriginalSpinH0 E μ hμ
  let lift := originalH0ToAtlasSections E μ hμ A
  have val (S : H) (y : Y) : lift S y = S.val y := originalH0ToAtlasSections_value E μ hμ A S y
  obtain ⟨S,matching⟩ := (boundedSpinPolePart_zero_iff_originalH0 E p d u μ A n hμ hd hp h0 nonzero hu s).1
    (congrArg Prod.snd zero)
  let f := boundedSpinNumerator E μ A p d u n s
  obtain ⟨hf,localRep⟩ := boundedSpinNumerator_spec E μ A p d u n s
  obtain ⟨g,hg,eq⟩ := (full_spin_jet_zero_iff_divisible n f hf).1 zero
  let := A.fb
  let := A.vb
  let := A.ha
  have tgt : ∀ᶠ z in 𝓝 (0:ℂ),z ∈ d.target := d.open_target.mem_nhds (h0 ▸ d.map_source hp)
  have rep : ∀ᶠ z in 𝓝[≠] (0:ℂ),lift S (d.symm z) = (z^n*g z) • u (d.symm z) := by
    filter_upwards [tgt.filter_mono nhdsWithin_le_nhds,eq.filter_mono nhdsWithin_le_nhds,localRep,self_mem_nhdsWithin]
      with z zt ef loc zn
    have yp : d.symm z ≠ p := fun e=>zn ((d.right_inv zt).symm.trans ((congrArg d e).trans h0))
    change s.val (d.symm z) = (f z/z^n) • u (d.symm z) at loc
    rw [val,matching _ yp,loc,ef,pow_add,mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero n zn)]
  have vanish := spinSection_preferred_jets_of_centered_power E p d u hd hp h0 hu (lift S) n g hg rep
  have Szero : S=0 := by
    apply sep
    rw [map_zero]
    funext i
    exact vanish i.val (lt_of_lt_of_le i.isLt le)
  apply Subtype.ext
  funext y
  by_cases yp : y=p
  · subst y
    exact ((boundedPoleSpinSections_mem E μ A p d u n s).mp s.property).1
  · have hs := matching y yp
    rw [Szero] at hs
    exact hs.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.boundedSpinPoleJets_eventually_injective
