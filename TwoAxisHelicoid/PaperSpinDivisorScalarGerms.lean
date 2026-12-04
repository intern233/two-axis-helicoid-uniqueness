import TwoAxisHelicoid.PaperSpinDivisorAtlasSections

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]
variable {M : Finset Y} (A : SpinEvenDifferential M) (N : SpinDivisorNeighborhoods M A.c)
local notation "B" => N.overlap A.k A.chart A.zero

/-- Scalar coefficients away from the divisor with the required order
in the actual marked charts. Only their germs off the marks matter. -/
def SpinDivisorScalarGerms (r : Y→ℂ) : Prop :=
  (∀ x∉M,ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω r x) ∧
  ∀ a : M,∃ h : ℂ→ℂ,AnalyticAt ℂ h 0 ∧
    ∀ᶠ w in 𝓝[≠] (0:ℂ),w^A.k a*r ((A.c a).symm w)=h w

theorem spinDivisor_punctured_chart_points (a : M) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), w∈(A.c a).target ∧ (A.c a).symm w∈N.sets a ∧ (A.c a).symm w∉M := by
  classical
  let c := A.c a
  have hc : (0:ℂ)∈c.target := A.zero a ▸ c.map_source (A.center a)
  have back : c.symm 0=(a:Y) := by rw [←A.zero a]; exact c.left_inv (A.center a)
  have ct : Tendsto c.symm (𝓝[≠] (0:ℂ)) (𝓝 (a:Y)) := back ▸ (c.continuousAt_symm hc).tendsto.mono_left nhdsWithin_le_nhds
  have diff := (M.erase (a:Y)).finite_toSet.isClosed.isOpen_compl.mem_nhds (show (a:Y)∉M.erase (a:Y) from Finset.notMem_erase _ _)
  filter_upwards [ct.eventually ((N.opens a).mem_nhds (N.center a)),ct.eventually diff,
    mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hc),self_mem_nhdsWithin] with w hw he ht hn
  refine ⟨ht,hw,fun h=>he (Finset.mem_erase.mpr ⟨?_,h⟩)⟩
  intro eq
  exact hn ((c.right_inv ht).symm.trans ((congrArg c eq).trans (A.zero a)))

theorem spinDivisor_original_read_germs (K : SpinDivisorCanonicalForms B)
    {s : ∀ x,(B).Line x} (hs : s∈surfaceOriginalSpinH0 (B).Line K.square K.original_square) :
    SpinDivisorScalarGerms A ((B).readSection false s) := by
  have hol := (K.originalH0_iff s).mp hs
  refine ⟨fun x hx=>((B).readSection_holomorphic_iff false hx s).mp (hol x),?_⟩
  intro a
  let c := A.c a
  have ct : (0:ℂ)∈c.target := A.zero a ▸ c.map_source (A.center a)
  have back : c.symm 0=(a:Y) := by rw [←A.zero a]; exact c.left_inv (A.center a)
  let h := (B).readSection true s ∘ c.symm
  refine ⟨h,?_,?_⟩
  · have ha := ((B).readSection_holomorphic_iff true (mem_iUnion.mpr ⟨a,N.center a⟩) s).mp (hol a)
    have hm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ((B).readSection true s) (c.symm 0) := back ▸ ha
    exact (hm.comp 0 (contMDiffAt_symm_of_mem_maximalAtlas (A.chart a) ct)).contDiffAt.analyticAt
  · filter_upwards [spinDivisor_punctured_chart_points A N a] with w hw
    have rel := (B).coordinate_relation false true hw.2.2 (mem_iUnion.mpr ⟨a,hw.2.1⟩) (s (c.symm w))
    change (B).readSection true s (c.symm w) = N.localValue 1 (fun j z=>(A.c j z)^A.k j) (c.symm w)*(B).readSection false s (c.symm w) at rel
    rw [N.localValue_on _ _ a hw.2.1,show A.c a (c.symm w)=w from c.right_inv hw.1] at rel
    exact rel.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDivisor_punctured_chart_points
#print axioms TwoAxisHelicoid.Paper.spinDivisor_original_read_germs
