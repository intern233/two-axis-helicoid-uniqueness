import TwoAxisHelicoid.PaperPhysicalCriticalTiltParameters
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Matrix Topology Metric Manifold Filter
open scoped Topology ContDiff Manifold

/-- A smooth cutoff that equals one on an arbitrary compact core of a real
surface. The supporting compact set is constructed inside that same surface. -/
theorem smooth_compact_cutoff_on_surface_core {M:Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {K:Set M} (ck:IsCompact K) :
    ∃ χ:M→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ q,0≤χ q) ∧ ∀ q∈K,χ q=1 := by
  let : LocallyCompactSpace M:=Manifold.locallyCompact_of_finiteDimensional (M:=M) 𝓘(ℝ,ℂ)
  obtain ⟨C,cc,inside⟩:=exists_compact_superset ck
  obtain ⟨χ,sm,bound,sup,one⟩:=exists_contMDiff_support_eq_eq_one_iff
    (I:=𝓘(ℝ,ℂ)) (n:=⊤) isOpen_interior ck.isClosed inside
  refine ⟨χ,sm,HasCompactSupport.of_support_subset_isCompact cc (sup ▸ interior_subset),fun q=>(bound (mem_range_self q)).1,?_⟩
  exact fun q hq=>(one q).mp hq

/-- The perturbed level is global even where the cutoff vanishes, and its
positive domain has compact closure. -/
def physicalTiltDefining {M:Type*} (Y:M→Fin 3→ℝ) (χ:M→ℝ) (v:(Fin 3→ℝ)×ℝ) (q:M):ℝ:=
  χ q*Real.exp (v.1 ⬝ᵥ Y q)-Real.exp v.2

theorem regular_tilt_domain_contains_compact_core {M:Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    {Y:M→Fin 3→ℝ} (sy:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    {K:Set M} (ck:IsCompact K) {χ:M→ℝ} (sc:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ χ)
    (compact:HasCompactSupport χ) (one:∀ q∈K,χ q=1)
    (good:Dense {v:(Fin 3→ℝ)×ℝ | ∀ q,physicalTiltDefining Y χ v q=0 →
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ) (physicalTiltDefining Y χ v) q≠0}) :
    ∃ ρ:M→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ ∧ K⊆{q|0<ρ q} ∧
      IsCompact (closure {q|0<ρ q}) ∧ ∀ q,ρ q=0→mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ) ρ q≠0 := by
  let V:=(Fin 3→ℝ)×ℝ
  let f:=fun pq:V×M=>physicalTiltDefining Y χ pq.1 pq.2
  have cont:Continuous f:=
    ((sc.continuous.comp continuous_snd).mul (Real.continuous_exp.comp
      (spatialDotBilinear.isBoundedBilinearMap.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (sy.continuous.comp continuous_snd))))).sub (Real.continuous_exp.comp (continuous_snd.comp continuous_fst))
  let p:V:=(0,-1)
  have inc:({p}:Set V) ×ˢ K ⊆ {pq|0<f pq}:=by
    rintro ⟨v,q⟩ ⟨(rfl : v=p),hq⟩
    change 0<χ q*Real.exp ((0:Fin 3→ℝ) ⬝ᵥ Y q)-Real.exp (-1)
    simpa only [zero_dotProduct,Real.exp_zero,one q hq,one_mul,sub_pos] using
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  obtain ⟨U,W,op,_,hp,hw,domain⟩:=generalized_tube_lemma isCompact_singleton ck (isOpen_lt continuous_const cont) inc
  obtain ⟨v,regular,vu⟩:=good.exists_mem_open op ⟨p,singleton_subset_iff.mp hp⟩
  let ρ:=physicalTiltDefining Y χ v
  have sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ:=
    (sc.mul (Real.contDiff_exp.contMDiff.comp ((spatialDotBilinear v.1).contDiff.contMDiff.comp sy))).sub contMDiff_const
  have sub:{q|0<ρ q}⊆support χ:=by
    intro q hq hc
    change 0<χ q*Real.exp _-Real.exp _ at hq
    rw [hc,zero_mul,zero_sub] at hq
    exact (neg_nonpos.mpr (Real.exp_pos _).le).not_gt hq
  exact ⟨ρ,sm,fun q hq=>domain (show (v,q)∈U ×ˢ W from ⟨vu,hw hq⟩),compact.isCompact.of_isClosed_subset isClosed_closure (closure_mono sub),regular⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_compact_cutoff_on_surface_core
#print axioms TwoAxisHelicoid.Paper.regular_tilt_domain_contains_compact_core
