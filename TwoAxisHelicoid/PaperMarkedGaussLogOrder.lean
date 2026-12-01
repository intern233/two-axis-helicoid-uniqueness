import TwoAxisHelicoid.PaperGivenRhombicOrders
import TwoAxisHelicoid.PaperMarkedWeierstrass
import TwoAxisHelicoid.PaperMarkedGaussDivisor

/-! Actual original-normal Gauss map and its measured logarithmic end
pole for every supplied holomorphic compactification and torus marking. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2200000

theorem paper_marked_gauss_actual {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∀ {L : PeriodPair} (J : OnePoint M ≃ₜ PeriodTorus L),J OnePoint.infty=0 →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    ∀ z∉L.lattice,paperMarkedGauss N J z=immersionGaussMap (paperMarkedCover J) z := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E hE
  intro L J zero hol inv z hz
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x : M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  have regular:=marked_harmonic_immersion_coordinates E (fun x : M=>WithLp.ofLp (x:E3)) 0 charts
    (compactifiedEndAtlas_isManifold E hE) J zero hol inv z hz
  have diff : DifferentiableAt ℝ (paperMarkedCover J) z:=
    (analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (regular.1 j)).differentiableAt
  obtain ⟨mem,cross⟩ := paper_given_marked_tangent hS unit E hE J zero hol inv z hz
  exact (oriented_map_weierstrass diff regular.2.2 (unit _ mem) cross).2

theorem paper_marked_gauss_log_order {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∀ {L : PeriodPair} (J : OnePoint M ≃ₜ PeriodTorus L),J OnePoint.infty=0 →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    meromorphicOrderAt (logDeriv (paperMarkedGauss N J)) 0=(-2:ℤ) := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  intro L J zero hol inv
  have actual:=paper_marked_gauss_actual standard.1.1 hS normal unit E hE J zero hol inv
  have loc {z : ℂ} (hz : z∉L.lattice) : paperMarkedGauss N J =ᶠ[𝓝 z] immersionGaussMap (paperMarkedCover J) :=
    Filter.mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hz) (fun w hw=>actual w hw)
  have off : ∀ᶠ z in 𝓝[≠] (0:ℂ),z∉L.lattice := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),self_mem_nhdsWithin] with z hz hn bad
    exact hz ⟨bad,hn⟩
  have same : logDeriv (paperMarkedGauss N J) =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative (paperMarkedCover J) :=
    off.mono fun _ hz=>(logDeriv_congr_nhds (loc hz)).self_of_nhds
  exact (meromorphicOrderAt_congr same).trans
    (paper_given_rhombic_orders standard hS normal unit E hE J zero hol inv).2.2.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_marked_gauss_actual
#print axioms TwoAxisHelicoid.Paper.paper_marked_gauss_log_order
