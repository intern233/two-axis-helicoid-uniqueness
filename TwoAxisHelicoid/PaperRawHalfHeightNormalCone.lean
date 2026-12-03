import TwoAxisHelicoid.PaperOriginalConeWeakGaussSide
import TwoAxisHelicoid.PaperRawWeakHeightSign
import TwoAxisHelicoid.PaperNormalParameters

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian Bornology
open scoped Topology ComplexConjugate Manifold ContDiff
noncomputable section

/-- On the original embedded surface with any compatible structure and supplied
normal, the sole extra geometric input after the measured height simple pole is
a physical cone at wrong-hemisphere points in one side of normalized height. -/
theorem paper_original_end_gauss_pole_of_half_height_normal_cone {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3→E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) (vertical : x3Axis⊆M) :
    letI := S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ (W : ℂ→ℂ) (d : ℝ),MeromorphicAt W 0 → meromorphicOrderAt W 0=(-1:ℤ) →
    (∀ᶠ z in 𝓝[≠] (0:ℂ),(E.coord.symm z : E3) 2=(W z).re+d) →
    let F:=fun p:M=>WithLp.ofLp (p:E3)
    let Y:=F ∘ E.coord.symm
    ∃ b : ℝ,let H:=fun z=>W z-I*(b/2:ℝ)
      (∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).im=0 ↔ Y z 0=0 ∧ Y z 1=0) ∧
      ∀ (direct upper : Bool) (A B : ℝ), 0≤A → 0≤B →
      (∀ᶠ z in 𝓝[≠] (0:ℂ), (if upper then 0<(H z).im else (H z).im<0) →
        (if direct then 0≤(N (E.coord.symm z : E3)) 2 else (N (E.coord.symm z : E3)) 2≤0) →
        centralHorizontalSquare Y z≤(A+B*|Y z 2|)^2) →
      MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
        meromorphicOrderAt (immersionGaussLogDerivative Y) 0=(-2:ℤ) ∧ Nonempty (CompactDoublePoleModel F) := by
  let _:=S
  let _:=hS.1
  intro E he W d mer ord height
  let F:=fun p:M=>WithLp.ofLp (p:E3)
  let Y:=F ∘ E.coord.symm
  let n:=fun z=>N (E.coord.symm z : E3)
  obtain ⟨b,axis,applySide⟩:=paper_original_end_gauss_pole_of_bounded_height_side
    hM normal hS vertical E he W d mer ord height
  refine ⟨b,axis,?_⟩
  intro direct upper A B Ap Bp cone
  have charts : ∀ e∈atlas ℂ M,HarmonicImmersionChart F e := by
    intro e eok z hz
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hM hS normal.continuous normal.unit e eok
    exact ⟨fun i=>(harm z hz).1.comp_CLM (ContinuousLinearMap.proj i),(harm z hz).2,(reg z hz).2⟩
  have target : ∀ᶠ z in 𝓝[≠] (0:ℂ),z∈E.coord.target := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have reg := target.mono fun z hz=>harmonic_immersion_chart_maximal charts he z hz
  have actual : ∀ᶠ z in 𝓝[≠] (0:ℂ),‖n z‖=1 ∧ stereoGauss (n z)=immersionGaussMap Y z :=
    target.mono fun z hz=>⟨normal.unit _ (E.coord.symm z).2,
      (paper_maximal_chart_weierstrass hM hS normal.continuous normal.unit E.coord he z hz).2⟩
  have line : ∀ᶠ z in 𝓝[≠] (0:ℂ),(W z-I*(b/2:ℝ)).im=0 → (n z) 2=0 := by
    filter_upwards [axis] with z ax eq
    obtain ⟨x,y⟩:=ax.mp eq
    have same : (E.coord.symm z : E3)=coordinateToEuclidean ![0,0,Y z 2] := by
      ext i
      fin_cases i
      · exact x
      · exact y
      · rfl
    change (N (E.coord.symm z : E3)) 2=0
    rw [same]
    exact paper_vertical_axis_normal_horizontal hM hS normal.continuous normal.unit vertical _
  obtain ⟨L,lp,side⟩:=original_height_cone_yields_weak_gauss_side (Y:=Y) (n:=n)
    direct upper mer ord height reg actual Ap Bp line cone
  apply applySide (if direct then (-1:ℝ) else 1) L (by cases direct <;> norm_num) lp
  cases upper
  · exact Or.inr side
  · exact Or.inl side
end
end TwoAxisHelicoid.Paper
