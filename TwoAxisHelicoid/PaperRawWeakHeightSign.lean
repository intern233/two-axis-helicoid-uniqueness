import TwoAxisHelicoid.PaperOriginalBoundedHeightSign
import TwoAxisHelicoid.PaperHeightAxisSymmetry
import TwoAxisHelicoid.PaperHeightAxisReality
import TwoAxisHelicoid.PaperOriginalGaussHeightSign
import TwoAxisHelicoid.PaperRawUnboundedGauss
import TwoAxisHelicoid.PaperPunctureDoublePoleModel
import TwoAxisHelicoid.PlacedHelicoidFrame

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bornology
open scoped Topology ComplexConjugate Manifold ContDiff

/-- On the actual embedded paper surface the axis supplies the Schwarz
involution, the single-valued logarithm and unbounded Gauss norms. Once the
measured height has a simple pole, the only remaining analytic sign input
is the tilt on the upper side of its normalized height on the original end.
The pole and its order in the conclusion are computed in that original chart. -/
theorem paper_original_end_gauss_pole_of_bounded_height_side {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3→E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) (vertical : x3Axis⊆M) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ (W : ℂ→ℂ) (d : ℝ), MeromorphicAt W 0 → meromorphicOrderAt W 0=(-1:ℤ) →
    (∀ᶠ z in 𝓝[≠] (0:ℂ), (E.coord.symm z : E3) 2=(W z).re+d) →
    let X := fun x:M => WithLp.ofLp (x:E3)
    let Y := X ∘ E.coord.symm
    ∃ b : ℝ, let H := fun z => W z-I*(b/2:ℝ)
      (∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).im=0 ↔ Y z 0=0 ∧ Y z 1=0) ∧
      ∀ s B : ℝ, s≠0 → 0≤B → ((∀ᶠ z in 𝓝[≠] (0:ℂ), 0<(H z).im → -B ≤ s * Real.log ‖immersionGaussMap Y z‖) ∨
        (∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).im<0 → -B ≤ s * Real.log ‖immersionGaussMap Y z‖)) →
        MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0=(-2:ℤ) ∧
        Nonempty (CompactDoublePoleModel X) := by
  let _ := S
  let _ := hS.1
  intro E hE W d mer order height
  let X := fun x:M => WithLp.ofLp (x:E3)
  let Y := X ∘ E.coord.symm
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)
  obtain ⟨surf,hs⟩ := hM
  let emb := surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp surf.closedEmbedding
  let j : surf.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top := j.symm.trans surf.topologicalType
  let _ := punctured_torus_is_path_connected surf.modelTorus
  let _ : ConnectedSpace M := top.symm.surjective.connectedSpace top.symm.continuous
  let _ := punctured_complex_curve_noncompact (0:PeriodTorus surf.modelTorus)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus surf.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have clM : IsClosed M := hs ▸ emb.isClosed_range
  have cl : IsClosedEmbedding X := C.toHomeomorph.isClosedEmbedding.comp clM.isClosedEmbedding_subtypeVal
  have charts : ∀ e∈atlas ℂ M,HarmonicImmersionChart X e := by
    intro e he z hz
    obtain ⟨re,ha⟩ := paper_induced_atlas_harmonic ⟨surf,hs⟩ hS normal.continuous normal.unit e he
    exact ⟨fun i => (ha z hz).1.comp_CLM (ContinuousLinearMap.proj i),(ha z hz).2,(re z hz).2⟩
  have axis (t : ℝ) : (![0,0,t] : Fin 3→ℝ)∈range X :=
    ⟨⟨coordinateToEuclidean ![0,0,t],vertical ⟨t,rfl⟩⟩,rfl⟩
  have act : ∀ᶠ z in 𝓝[≠] (0:ℂ), Y z 2=(W z).re+d := height
  have ord := meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) order
  have diff := mer.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨hm,ho⟩ := actual_height_double_pole_of_holomorphic_real_part Y W d act diff mer.deriv (by simpa using ord)
  have large := paper_vertical_axis_forces_unbounded_gauss ⟨surf,hs⟩ normal hS vertical E hE hm ho
  have nz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp (by rw [ho]; norm_num)
  have logg := vertical_axis_gauss_log_of_regular_height X cl charts axis E hE nz
  obtain ⟨f,b,K,_,_,move,ht,kt,left,right⟩ := vertical_axis_in_exterior_height_coordinate X cl charts axis E hE mer order act
  let H (z : ℂ) := W z-I*(b/2:ℝ)
  have l : ∀ᶠ z in 𝓝[≠] (0:ℂ), K (H z)=z := left.mono fun _ h => h.1
  have r : ∀ᶠ ξ in cobounded ℂ, H (K ξ)=ξ := right.mono fun _ h => h.1
  have phys : ∀ᶠ ξ in cobounded ℂ, X (E.coord.symm (K (conj ξ)))=halfTurnZ (X (E.coord.symm (K ξ))) :=
    right.mono fun _ h => h.2.2.2.2.1
  have line := real_height_line_is_physical_axis cl.injective E kt r phys
  refine ⟨b,?_,?_⟩
  · filter_upwards [ht.eventually line,l] with z eq kz
    change (H z).im=0 ↔ X (E.coord.symm (K (H z))) 0=0 ∧ X (E.coord.symm (K (H z))) 1=0 at eq
    change (H z).im=0 ↔ X (E.coord.symm z) 0=0 ∧ X (E.coord.symm z) 1=0
    rw [kz] at eq
    exact eq
  · intro s B sn bp sign
    have refl : ∀ᶠ ξ in cobounded ℂ, Real.log ‖immersionGaussMap Y (K (conj ξ))‖ = -Real.log ‖immersionGaussMap Y (K ξ)‖ :=
      right.mono fun _ h => h.2.2.2.2.2.2
    have side : ∃ t : ℝ, t≠0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), 0<(H z).im →
        -B ≤ t * Real.log ‖immersionGaussMap Y z‖ := by
      rcases sign with up|down
      · exact ⟨s,sn,up⟩
      · refine ⟨-s,neg_ne_zero.mpr sn,?_⟩
        have tc : Tendsto (fun w : ℂ => conj w) (cobounded ℂ) (cobounded ℂ) := by
          apply tendsto_norm_atTop_iff_cobounded.mp
          simpa only [norm_conj] using (tendsto_norm_cobounded_atTop : Tendsto (fun z:ℂ => ‖z‖) (cobounded ℂ) atTop)
        have ct : Tendsto (fun z => conj (H z)) (𝓝[≠] (0:ℂ)) (cobounded ℂ) := tc.comp ht
        have back : Tendsto (fun z => K (conj (H z))) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := kt.comp ct
        filter_upwards [back.eventually down,ct.eventually r,ht.eventually refl,l] with z lo eq odd kz
        intro pos
        have opposite : (H (K (conj (H z)))).im<0 := by
          rw [show H (K (conj (H z)))=conj (H z) from eq,conj_im]
          exact neg_lt_zero.mpr pos
        have bnd := lo opposite
        change Real.log ‖immersionGaussMap Y (K (conj (H z)))‖ = -Real.log ‖immersionGaussMap Y (K (H z))‖ at odd
        rw [kz] at odd
        rw [odd] at bnd
        linarith
    obtain ⟨t,nt,upper⟩ := side
    obtain ⟨mg,og⟩ := original_gauss_log_order_of_bounded_height_side (Y:=Y) mer order (-(I*(b/2:ℝ)))
      (by simpa only [H,sub_eq_add_neg] using l) (by simpa only [H,sub_eq_add_neg] using r) refl logg large nt bp
      (by simpa only [H,sub_eq_add_neg] using upper)
    have eq : (HelicoidSpatialFrame.standard.homeo ∘ X) ∘ E.coord.symm=Y := by
      funext z
      exact HelicoidSpatialFrame.standard_apply _
    exact ⟨mg,og,compactDoublePoles_of_measured_height_and_gauss charts HelicoidSpatialFrame.standard E hE W d
      (by filter_upwards [act] with z val; rw [HelicoidSpatialFrame.standard_apply]; exact val) diff mer.deriv (by simpa using ord)
      (eq ▸ mg) (eq ▸ og)⟩

end TwoAxisHelicoid.Paper
