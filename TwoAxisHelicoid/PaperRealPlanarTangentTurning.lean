import TwoAxisHelicoid.PaperRealDiffeomorphismSpinFrame
import TwoAxisHelicoid.PaperSmoothPlanarSpinSplitting

noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology TopologicalSpace Filter Bundle CategoryTheory Manifold
open scoped Topology ContDiff Manifold Bundle
local notation "Rplane" => 𝓘(ℝ,ℂ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The tangent lift of any embedded regular closed curve winds oddly in
the derivative frame of an arbitrary real diffeomorphism to a plane domain. -/
theorem real_planar_embedded_fiber_parity (D : Opens ℂ) (F₀ : Y ≃ₘ^∞⟮Rplane,Rplane⟯ D)
    (k : SpinEmbeddedCircle Y) :
    puncturedSpinParity (geometricSingularH1Map (spinFrameCoordinate (smoothPlaneTangentFrame D F₀))
      (regularCurveTangentH1 k.curve.map k.curve.smooth k.curve.regular))=1 := by
  let u := k.curve.map
  let smooth := k.curve.smooth
  let v_curve := (⟨F₀,F₀.continuous⟩ : C(Y,D)).comp u
  let γ : ℝ → ℂ := fun t => (v_curve (t : OrientationCircle)).1
  have hvel (t : ℝ) : surfaceCurveVelocity v_curve t =
      (show ℂ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F₀ (u (t : OrientationCircle)) (surfaceCurveVelocity u t)) := by
    let y := u (t : OrientationCircle)
    let z := F₀ y
    let f : ℝ → ℂ := fun r => chartAt ℂ y (u (r : OrientationCircle))
    let g : ℂ → ℂ := chartAt ℂ z ∘ F₀ ∘ (chartAt ℂ y).symm
    have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (smooth t)).2.contDiffAt
    have hf : HasDerivAt f (surfaceCurveVelocity u t) t :=
      (hf_cd.differentiableAt (by simp)).hasDerivAt
    have hmd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F₀ y := F₀.contMDiff.mdifferentiable (by simp) y
    let L_F : ℂ →L[ℝ] ℂ :=
      (tangentSpaceCastModel 𝓘(ℝ,ℂ) z).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F₀ y).comp (tangentSpaceCastModel 𝓘(ℝ,ℂ) y).symm.toContinuousLinearMap)
    have hg_fd : HasFDerivAt g L_F (f t) := by
      have h1 : HasFDerivWithinAt g L_F univ (f t) := by
        simpa only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
          g, f, z, y, L_F] using hmd.hasMFDerivAt.2
      exact hasFDerivWithinAt_univ.mp h1
    have hcomp_d : HasDerivAt (g ∘ f)
        (L_F (surfaceCurveVelocity u t)) t := by
      simpa [ContinuousLinearMap.comp_apply] using
        (hg_fd.comp t hf.hasFDerivAt).hasDerivAt
    have hev : (fun r : ℝ => chartAt ℂ z (v_curve (r : OrientationCircle))) =ᶠ[𝓝 t] (g ∘ f) := by
      have hsrc : ∀ᶠ r : ℝ in 𝓝 t, u (r : OrientationCircle) ∈ (chartAt ℂ y).source :=
        smooth.continuous.continuousAt ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))
      filter_upwards [hsrc] with r hr
      change chartAt ℂ z (F₀ (u (r : OrientationCircle))) =
        chartAt ℂ z (F₀ ((chartAt ℂ y).symm (chartAt ℂ y (u (r : OrientationCircle)))))
      rw [(chartAt ℂ y).left_inv hr]
    exact (hcomp_d.congr_of_eventuallyEq hev).deriv
  have hγ : ContDiff ℝ 1 γ := by
    apply contMDiff_iff_contDiff.mp
    exact ((openSubsetRealInclusion D).contMDiff.of_le (by simp)).comp ((F₀.contMDiff.of_le (by simp)).comp smooth)
  have hr (t : ℝ) : deriv γ t≠0 := by
    change surfaceCurveVelocity v_curve t≠0
    rw [hvel]
    intro h
    let d := F₀.mfderivToContinuousLinearEquiv (by simp) (u (t:OrientationCircle))
    exact k.curve.regular t (d.injective (h.trans d.map_zero.symm))
  have hp : Function.Periodic γ 1 := fun t=>congrArg (fun x : OrientationCircle=>(v_curve x : ℂ)) (AddCircle.coe_add_period 1 t)
  have hi : ∀ t h : ℝ,h∈Ioo (0:ℝ) 1 → γ (t+h)≠γ t := by
    intro t h hh equal
    have e : u ((t+h:ℝ):OrientationCircle)=u (t:OrientationCircle) := F₀.injective (Subtype.ext equal)
    have a := QuotientAddGroup.eq.mp (k.injective e)
    have hm : h∈AddSubgroup.zmultiples (1:ℝ) := by simpa [sub_eq_add_neg,add_assoc] using a
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    have nr : (n:ℝ)=h := by simpa using hn
    have pos : (0:ℤ)<n := by exact_mod_cast (nr.symm ▸ hh.1 : (0:ℝ)<(n:ℝ))
    have lt : n<(1:ℤ) := by exact_mod_cast (nr.symm ▸ hh.2 : (n:ℝ)<1)
    omega
  let p := circleLoopPath (regularCurveDirection γ hγ hr) (regularCurveDirection_closed hγ («ω» := 0) (by simpa using hp) hr)
  have out : actualCircleSquareParity (geometricLoopHomologyClass p)=1 := (singular_direction_class_of_simple_planar_loop hγ hp hr hi).1
  change actualCircleSquareParity (geometricSingularH1Map spinFiberUnitDirection
    (geometricSingularH1Map (spinFrameCoordinate (smoothPlaneTangentFrame D F₀)) (geometricLoopHomologyClass _)))=1
  rw [geometricLoopHomologyClass_map,geometricLoopHomologyClass_map]
  refine Eq.trans (congrArg actualCircleSquareParity ?_) out
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex Circle).homologyι 1)).mp inferInstance
  rw [generalLoopClass_opcycles,generalLoopClass_opcycles]
  apply generalPathEdgeClass_congr_points
  intro t
  apply Circle.ext
  have atFrame := (smoothPlaneTangentFrame_apply D F₀ ((regularCurveTangentLoop u smooth k.curve.regular) t)).2
  have eqdir : ((smoothPlaneTangentFrame D F₀ ((regularCurveTangentLoop u smooth k.curve.regular) t)).2:ℂ) = deriv γ t.1 := atFrame.trans (hvel t.1).symm
  exact congrArg (fun z : ℂ=>z/(‖z‖:ℂ)) eqdir

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.real_planar_embedded_fiber_parity
