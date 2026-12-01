import TwoAxisHelicoid.ContinuousHolomorphicSquareManifold
import TwoAxisHelicoid.PaperComplexLineRootExtension
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! The square criterion for arbitrary genuine holomorphic line bundles.
The target can be the actual cotangent bundle of ANY Riemann surface.
No global cotangent trivialization, torus, nonzero section, or model is used. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (eW : W ≃L[ℂ] ℂ)
variable (E K : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)]
variable (μ : ∀ b,E b → K b)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
    (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

omit [ChartedSpace ℂ Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)] in
include eW hhom hsurj in
theorem quadraticModelFiber_ne_zero (b : Y) {v : E b} (hv : v≠0) : μ b v≠0 := by
  intro hn
  let e:=trivializationAt W K b
  let k:=e.continuousLinearEquivAt ℂ b (mem_baseSet_trivializationAt W K b)
  obtain ⟨w,hw⟩ := hsurj b (k.symm (eW.symm 1))
  have eq:=complexLineRootCoordinate_spec E b v hv w
  rw [← eq,hhom,hn,smul_zero] at hw
  have h1:=congrArg (fun v => eW (k v)) hw
  simp at h1

include eW hμ hhom hsurj in
theorem quadraticModel_section_holomorphic_iff
    (S : ∀ b,E b) (q : Y)
    (hc : ∀ᶠ b in 𝓝 q,ContinuousAt (fun x => (⟨x,S x⟩ : Bundle.TotalSpace ℂ E)) b) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x => (⟨x,S x⟩ : Bundle.TotalSpace ℂ E)) q ↔
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
      (fun x => (⟨x,μ x (S x)⟩ : Bundle.TotalSpace W K)) q := by
  constructor
  · intro h
    exact (hμ ⟨q,S q⟩).comp q h
  · intro h
    let e:=trivializationAt ℂ E q
    let k:=trivializationAt W K q
    have he : q∈e.baseSet:=mem_baseSet_trivializationAt ℂ E q
    have hk : q∈k.baseSet:=mem_baseSet_trivializationAt W K q
    let s : Y → Bundle.TotalSpace ℂ E:=fun b => ⟨b,e.symm b 1⟩
    let f : Y → ℂ:=fun b => (e ⟨b,S b⟩).2
    let p : Y → ℂ:=fun b => eW (k ⟨b,μ b (e.symm b 1)⟩).2
    let g : Y → ℂ:=fun b => eW (k ⟨b,μ b (S b)⟩).2
    have hs : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω s q := by
      have hh := (e.contMDiffOn_symm (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
        (e.open_target.mem_nhds (show (q,(1:ℂ))∈e.target from e.mem_target.mpr he))
      apply (hh.comp q (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds he] with b hb
      exact e.mk_symm hb 1
    have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω p q :=
      eW.contDiff.contMDiff.contMDiffAt.comp q (((k.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
        (k.open_source.mem_nhds (k.mem_source.mpr hk))).comp q
          ((hμ (s q)).comp q hs)).snd
    have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g q :=
      eW.contDiff.contMDiff.contMDiffAt.comp q (((k.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
        (k.open_source.mem_nhds (k.mem_source.mpr hk))).comp q h).snd
    have hn : p q≠0 := by
      let A:=e.continuousLinearEquivAt ℂ q he
      let B:=k.continuousLinearEquivAt ℂ q hk
      have hv : e.symm q 1≠0 := by
        intro hz
        have : A (e.symm q 1)=1:=by exact A.apply_symm_apply 1
        rw [hz,map_zero] at this
        exact zero_ne_one this
      have hn:=quadraticModelFiber_ne_zero eW E K μ hhom hsurj q hv
      intro hz
      exact hn (B.injective (eW.injective (hz.trans (map_zero eW).symm) |>.trans (map_zero B).symm))
    have hfcontinuous : ∀ᶠ b in 𝓝 q,ContinuousAt f b := by
      filter_upwards [hc,e.open_baseSet.mem_nhds he] with b hbc hb
      exact ((e.continuousAt (e.mem_source.mpr hb)).comp hbc).snd
    have hsq : (fun b => f b^2)=ᶠ[𝓝 q] fun b => g b/p b := by
      filter_upwards [e.open_baseSet.mem_nhds he,k.open_baseSet.mem_nhds hk,
        hp.continuousAt.eventually_ne hn] with b heb hkb hpb
      have hv : S b=(e ⟨b,S b⟩).2 • e.symm b 1 := by
        let A:=e.continuousLinearEquivAt ℂ b heb
        apply A.injective
        rw [map_smul]
        change (e ⟨b,S b⟩).2=(e ⟨b,S b⟩).2*A (A.symm 1)
        rw [A.apply_symm_apply,mul_one]
      apply (eq_div_iff hpb).mpr
      change (e ⟨b,S b⟩).2^2*eW (k ⟨b,μ b (e.symm b 1)⟩).2=eW (k ⟨b,μ b (S b)⟩).2
      rw [show μ b (S b)=(e ⟨b,S b⟩).2^2 • μ b (e.symm b 1) by calc
        μ b (S b)=μ b ((e ⟨b,S b⟩).2 • e.symm b 1):=congrArg (μ b) hv
        _=(e ⟨b,S b⟩).2^2 • μ b (e.symm b 1):=hhom b _ _]
      rw [(k.linear ℂ hkb).map_smul,map_smul]
      rfl
    have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun b => g b/p b) q :=
      (contDiffAt_fst.div contDiffAt_snd hn : ContDiffAt ℂ ω (fun z : ℂ × ℂ => z.1/z.2) (g q,p q)).contMDiffAt.comp q (hg.prodMk_space hp)
    have hf:=contMDiffAt_of_continuous_square hfcontinuous (hd.congr_of_eventuallyEq hsq)
    exact (Bundle.contMDiffAt_section q).mpr hf

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadraticModel_section_holomorphic_iff
