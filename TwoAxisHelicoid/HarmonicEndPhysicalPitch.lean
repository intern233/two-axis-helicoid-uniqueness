import TwoAxisHelicoid.HarmonicEndComparisonHelicoid
import TwoAxisHelicoid.CoaxialHelicoidPitchRigidity
import TwoAxisHelicoid.AffineHelicoidAsymptotics
import TwoAxisHelicoid.HelicoidGraphPositionalAsymptote

/-! The integer coefficient is the signed physical angular speed of
any prescribed coaxial positional asymptote of the same immersion. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set
set_option maxHeartbeats 1800000

theorem harmonic_integer_physical_pitch {t a c β:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (hc:c≠0) (m:ℤ) {X:ℂ → Fin 3 → ℝ}
    (hX:TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (hh:∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=coordinateData t a c ht z 2)
    (hg:∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=thetaGauss t a m z)
    (physical:ApproachesSetAtInfinity (range (harmonicTorusImmersion hX))
      (range (axisRuledHelicoid I β 0))) : 2*(a-(m:ℝ))/c=β := by
  let α:=2*(a-(m:ℝ))/c
  have non:α≠0:=integer_helicoidal_pitch_ne_zero ha hc m
  let Y:=harmonicTorusImmersion hX
  have cy:Continuous Y:=by
    apply periodTorusLift_continuous_punctured _ _ _
    intro z hz
    exact (hX.differentiable z hz).continuousAt.congr (punctureFilledMap_eventuallyEq hz).symm
  obtain ⟨b,graph,calibrated⟩:=harmonic_integer_end_comparison_helicoid ht ha hc m hX hh hg
  let A:=axisSpatialNormalization non ![0,0,b]
  let C:(Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ):=α⁻¹ • verticalRotation (-1)
  let B: (Fin 3 → ℝ) → (Fin 3 → ℝ):=fun v=>![0,0,b]+C v
  have BA (v:Fin 3 → ℝ):B (A v)=v:=by
    rw [show A v=verticalRotation I (α • (verticalRotation I v-verticalRotation I ![0,0,b])) from
      axisSpatialNormalization_apply non _ v]
    ext j
    fin_cases j <;> simp [B,C,verticalRotation_apply] <;> field_simp
    ring
  have AB (v:Fin 3 → ℝ):A (B v)=v:=by
    rw [show A (B v)=verticalRotation I (α • (verticalRotation I (B v)-verticalRotation I ![0,0,b])) from
      axisSpatialNormalization_apply non _ (B v)]
    ext j
    fin_cases j <;> simp [B,C,verticalRotation_apply] <;> field_simp
  have pair:range (fun q:ℝ × ℝ=>standardHelicoid q.1 q.2)=
      range (fun w:ℂ=>standardHelicoid w.re w.im):=by
    ext v
    constructor
    · rintro ⟨⟨r,s⟩,rfl⟩;exact ⟨⟨r,s⟩,rfl⟩
    · rintro ⟨w,rfl⟩;exact ⟨(w.re,w.im),rfl⟩
  have forward:ApproachesSetAtInfinity (range (fun w:ℂ=>standardHelicoid w.re w.im))
      (range (A ∘ Y)):=by
    have h:=(graph.positional_asymptote (coordinateToTube.continuous.comp (A.continuous.comp cy))).2
    have eq:tubeCartesian ∘ (coordinateToTube ∘ A ∘ Y)=A ∘ Y:=by
      funext q
      exact tubeCartesian_coordinateToTube _
    simpa only [pair,eq] using h
  have back:=forward.affine_image C ![0,0,b]
  have left:B '' range (fun w:ℂ=>standardHelicoid w.re w.im)=
      A ⁻¹' range (fun w:ℂ=>standardHelicoid w.re w.im):=by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa only [mem_preimage,AB] using hw
    · intro hv
      exact ⟨A v,hv,BA v⟩
  have right:B '' range (A ∘ Y)=range Y:=by
    rw [← range_comp]
    congr 1
    funext q
    exact BA (Y q)
  change ApproachesSetAtInfinity (B '' _) (B '' _) at back
  rw [left,right] at back
  change A ⁻¹' range (fun w:ℂ=>standardHelicoid w.re w.im)=range (axisRuledHelicoid I α 0) at calibrated
  rw [calibrated] at back
  exact (coaxial_pitch_and_phase_of_common_end back physical).1

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.harmonic_integer_physical_pitch
