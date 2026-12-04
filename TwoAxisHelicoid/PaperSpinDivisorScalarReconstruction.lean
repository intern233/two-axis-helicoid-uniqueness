import TwoAxisHelicoid.PaperSpinDivisorScalarGerms

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology Manifold ContDiff
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]
variable {M : Finset Y} (A : SpinEvenDifferential M) (N : SpinDivisorNeighborhoods M A.c)
local notation "B" => N.overlap A.k A.chart A.zero

/-- A scalar with the required divisor in the marked parameters gives a
global holomorphic section of the original spin square. -/
theorem spinDivisor_original_of_germs (K : SpinDivisorCanonicalForms B)
    (r : Y→ℂ) (good : SpinDivisorScalarGerms A r) :
    ∃ s∈surfaceOriginalSpinH0 (B).Line K.square K.original_square,
      ∀ x∉M,(B).readSection false s x=r x := by
  classical
  choose h analytic germ using good.2
  let v (x : Y) := if hx : x∈M then h ⟨x,hx⟩ 0 else (B).t x*r x
  let s := (B).glueSection r v
  have coords := (B).glueSection_coordinates r v (fun x hx=>dite_eq_right (show x∉M from hx.1))
  refine ⟨s,(K.originalH0_iff s).mpr ?_,coords.1⟩
  intro x
  by_cases hm : x∈M
  · let a : M := ⟨x,hm⟩
    let c := A.c a
    have hc : x∈c.source := A.center a
    have zero : c x=0 := A.zero a
    have hv : x∈(B).V := mem_iUnion.mpr ⟨a,N.center a⟩
    apply ((B).readSection_holomorphic_iff true hv s).mpr
    have hol := ((analytic a).contDiffAt.contMDiffAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (h a) 0)
    rw [←zero] at hol
    apply (hol.comp x (contMDiffAt_of_mem_maximalAtlas (A.chart a) hc)).congr_of_eventuallyEq
    have p := eventually_nhdsWithin_iff.mp (germ a)
    rw [←zero] at p
    have transport := (c.continuousAt hc).eventually p
    have exc := (M.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (show x∉M.erase x from Finset.notMem_erase _ _)
    filter_upwards [(N.opens a).mem_nhds (N.center a),exc,transport] with z hz outside he
    rw [coords.2 z (mem_iUnion.mpr ⟨a,hz⟩)]
    change v z=h a (c z)
    by_cases eq : z=x
    · subst z
      simp [v,hm,a,zero]
    · have unm : z∉M := fun mem=>outside (Finset.mem_erase.mpr ⟨eq,mem⟩)
      have nz : c z≠c x := fun eqv=>eq (c.injOn (N.contained a hz) hc eqv)
      have result := he nz
      rw [c.left_inv (N.contained a hz)] at result
      change (if hz' : z∈M then h ⟨z,hz'⟩ 0 else N.localValue 1 (fun j p=>(A.c j p)^A.k j) z*r z)=_
      rw [dite_eq_right unm,N.localValue_on _ _ a hz]
      exact result
  · apply ((B).readSection_holomorphic_iff false hm s).mpr
    apply (good.1 x hm).congr_of_eventuallyEq
    filter_upwards [(B).openU.mem_nhds hm] with z hz
    exact coords.1 z hz

/-- The values on the complement of the divisor determine every original
holomorphic section, including its fibers at the ramification points. -/
theorem spinDivisor_original_read_injective (K : SpinDivisorCanonicalForms B)
    {s t : ∀ x,(B).Line x} (hs : s∈surfaceOriginalSpinH0 (B).Line K.square K.original_square)
    (ht : t∈surfaceOriginalSpinH0 (B).Line K.square K.original_square)
    (eq : ∀ x∉M,(B).readSection false s x=(B).readSection false t x) : s=t := by
  classical
  funext x
  by_cases hm : x∈M
  · let a : M := ⟨x,hm⟩
    let c := A.c a
    have ct : (0:ℂ)∈c.target := A.zero a ▸ c.map_source (A.center a)
    have back : c.symm 0=x := by rw [←A.zero a]; exact c.left_inv (A.center a)
    have hv : x∈(B).V := mem_iUnion.mpr ⟨a,N.center a⟩
    apply (B).readSection_injectiveAt true hv s t
    have toward : Tendsto c.symm (𝓝[≠] (0:ℂ)) (𝓝 x) := back ▸ (c.continuousAt_symm ct).tendsto.mono_left nhdsWithin_le_nhds
    have ls := (((B).readSection_holomorphic_iff true hv s).mp ((K.originalH0_iff s).mp hs x)).continuousAt.tendsto.comp toward
    have lt := (((B).readSection_holomorphic_iff true hv t).mp ((K.originalH0_iff t).mp ht x)).continuousAt.tendsto.comp toward
    apply tendsto_nhds_unique_of_eventuallyEq ls lt
    filter_upwards [spinDivisor_punctured_chart_points A N a] with w hw
    exact congrArg (fun v=>((B).core.localTriv true ⟨c.symm w,v⟩).2)
      ((B).readSection_injectiveAt false hw.2.2 s t (eq _ hw.2.2))
  · exact (B).readSection_injectiveAt false hm s t (eq x hm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDivisor_original_of_germs
#print axioms TwoAxisHelicoid.Paper.spinDivisor_original_read_injective
