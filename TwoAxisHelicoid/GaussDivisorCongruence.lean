import TwoAxisHelicoid.NullGaussDivisor

/-! The complete zero/pole data depend only on the actual function on the
punctured torus, not its arbitrary extension at lattice points. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1800000

theorem GaussZeroPoleData.congr_off {t a : ℝ} {ht : 0<t} {g h : ℂ → ℂ}
    (data : GaussZeroPoleData t a ht g) (ha : a∈Ioo (0:ℝ) 1)
    (eq : ∀ z∉(rhombicPeriodPair t ht).lattice,h z=g z) : GaussZeroPoleData t a ht h := by
  let L:=rhombicPeriodPair t ht
  have loc {z : ℂ} (hz : z∉L.lattice) : h =ᶠ[𝓝 z] g :=
    Filter.mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hz) (fun w hw=>eq w hw)
  have pos : (a:ℂ)∉L.lattice:=real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have neg : -(a:ℂ)∉L.lattice:=by simpa using pos
  have invloc : (fun z=>(h z)⁻¹) =ᶠ[𝓝 (-(a:ℂ))] fun z=>(g z)⁻¹ := (loc neg).fun_comp Inv.inv
  refine ⟨?_,?_,?_,?_,?_,data.positive_analytic.congr (loc pos).symm,?_,?_,
    data.negative_analytic.congr invloc.symm,?_,?_⟩
  · intro z hz
    exact (data.analytic z hz).congr (loc ((not_mem_gaussLogPoleSet _ _ _).mp hz).1).symm
  · intro z hz
    rw [eq z ((not_mem_gaussLogPoleSet _ _ _).mp hz).1]
    exact data.nonzero z hz
  · intro z ω hω hz
    have off:=((not_mem_gaussLogPoleSet _ _ _).mp hz).1
    have off' : z+ω∉L.lattice:=fun bad=>off (by simpa using L.lattice.sub_mem bad hω)
    rw [eq (z+ω) off',eq z off]
    exact data.periodic z ω hω hz
  · intro z hz
    have off:=((not_mem_gaussLogPoleSet _ _ _).mp hz).1
    have off' : conj z∉L.lattice:=fun bad=>off (by simpa using rhombic_conj_mem ht bad)
    rw [eq (conj z) off',eq z off]
    exact data.conjugation z hz
  · intro z hz
    have off:=((not_mem_gaussLogPoleSet _ _ _).mp hz).1
    rw [eq (-z) (by simpa using off),eq z off]
    exact data.neg_product z hz
  · rw [eq a pos]
    exact data.positive_zero
  · rw [(loc pos).deriv_eq]
    exact data.positive_simple
  · rw [eq (-a) neg]
    exact data.negative_zero
  · rw [invloc.deriv_eq]
    exact data.negative_simple

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.GaussZeroPoleData.congr_off
