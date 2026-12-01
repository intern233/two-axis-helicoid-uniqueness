import TwoAxisHelicoid.PaperTorusSingularGeneration

/-! The actual mod-two singular class of a loop vanishes exactly when
its lattice displacement is twice another lattice vector. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology CategoryTheory
open scoped Topology
set_option maxHeartbeats 1200000
variable (L : PeriodPair)

theorem torusLoopHomologyClass_coordinates_lift
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1) :
    torusSingularH1Equiv L (torusLoopHomologyClass L γ)=
      (((L.latticeEquivProd ν).1 : ZMod 2),((L.latticeEquivProd ν).2 : ZMod 2)) := by
  change (singularHomologyCharacter L (latticeCharacterFromPair L (1,0)) (torusLoopHomologyClass L γ),
    singularHomologyCharacter L (latticeCharacterFromPair L (0,1)) (torusLoopHomologyClass L γ))=_
  rw [torusLoopHomologyClass_character_lift L _ z γ f hf h0 ν h1,
    torusLoopHomologyClass_character_lift L _ z γ f hf h0 ν h1]
  simp [latticeCharacterFromPair]

theorem torusLoopHomologyClass_eq_zero_iff_twice
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1) :
    torusLoopHomologyClass L γ=0 ↔ ∃ η : L.lattice,ν=(2 : ℤ) • η := by
  rw [← (torusSingularH1Equiv L).map_eq_zero_iff,
    torusLoopHomologyClass_coordinates_lift L z γ f hf h0 ν h1]
  constructor
  · intro h
    have hx : ((L.latticeEquivProd ν).1 : ZMod 2)=0 := congrArg Prod.fst h
    have hy : ((L.latticeEquivProd ν).2 : ZMod 2)=0 := congrArg Prod.snd h
    obtain ⟨a,ha⟩ := ZMod.intCast_eq_zero_iff_even.mp hx
    obtain ⟨b,hb⟩ := ZMod.intCast_eq_zero_iff_even.mp hy
    refine ⟨L.latticeEquivProd.symm (a,b),?_⟩
    apply L.latticeEquivProd.injective
    rw [map_zsmul,L.latticeEquivProd.apply_symm_apply,two_zsmul]
    exact Prod.ext ha hb
  · rintro ⟨η,rfl⟩
    simp [zsmul_eq_mul,show (2 : ZMod 2)=0 from by decide]

/-- A primitive essential embedded period determines a nonzero actual
singular class, not merely a nonzero label in a substitute coordinate type. -/
theorem torusLoopHomologyClass_ne_zero_of_primitive
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1)
    (primitive : ∀ k : ℤ,∀ η∈L.lattice,ν.1=(k : ℝ) • η → k=1 ∨ k= -1) :
    torusLoopHomologyClass L γ≠0 := by
  intro hz
  obtain ⟨η,he⟩ := (torusLoopHomologyClass_eq_zero_iff_twice L z γ f hf h0 ν h1).mp hz
  have hp := primitive 2 η.1 η.2 (by
    have h := congrArg Subtype.val he
    simpa [zsmul_eq_mul,Complex.real_smul] using h)
  norm_num at hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusLoopHomologyClass_eq_zero_iff_twice
#print axioms TwoAxisHelicoid.Paper.torusLoopHomologyClass_ne_zero_of_primitive
