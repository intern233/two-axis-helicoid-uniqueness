import TwoAxisHelicoid.PaperMultiplierTurningLift
import TwoAxisHelicoid.EssentialPlanarTurning

/-! Actual topological winding numbers of regular embedded curve tangents.
These results identify the manuscript's mod-two turning with the existing
secant homotopies; they do not rename the fundamental group as homology. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
set_option maxHeartbeats 1200000

/-- The square-cover lifting obstruction is the parity of mathlib's actual
integer winding number. Both implications construct or use genuine lifts. -/
theorem circleLoopWinding_even_iff_square_lift (w : C(unitInterval,Circle)) (hw : w 1=w 0) :
    Even (circleLoopWinding w hw) ↔
      ∃ u : C(unitInterval,Circle),(∀ s,u s^2=w s) ∧ u 1=u 0 := by
  constructor
  · intro he
    obtain ⟨θ,hθ⟩ := circleLoop_exists_angle w hw
    have hd := circleLoopWinding_eq_lift w hw θ hθ
    have ht : θ 1-θ 0=2*Real.pi*(circleLoopWinding w hw : ℝ) := by
      have hh := (eq_div_iff (show (2 : ℝ)*Real.pi≠0 by positivity)).mp hd
      linarith
    let u : C(unitInterval,Circle) := ⟨fun s => Circle.exp (θ s/2),
      Circle.exp.continuous.comp (θ.continuous.div_const 2)⟩
    refine ⟨u,?_,(circle_half_angle_closes_iff_even θ (circleLoopWinding w hw) ht).mpr he⟩
    intro s
    change Circle.exp (θ s/2)^2=w s
    rw [← Circle.exp_natCast_mul]
    convert hθ s using 1
    congr 1
    ring
  · rintro ⟨u,hu,huc⟩
    obtain ⟨θ,hθ⟩ := circleLoop_exists_angle u huc
    let θ₂ : C(unitInterval,ℝ) := ⟨fun s => 2*θ s,continuous_const.mul θ.continuous⟩
    have hθ₂ (s : unitInterval) : Circle.exp (θ₂ s)=w s := by
      change Circle.exp (2*θ s)=w s
      calc
        Circle.exp (2*θ s) = Circle.exp (θ s)^2 := by
          simpa using (Circle.exp_natCast_mul (n:=2) (x:=θ s))
        _ = w s := by rw [hθ s,hu s]
    have h₁ := circleLoopWinding_eq_lift u huc θ hθ
    have h₂ := circleLoopWinding_eq_lift w hw θ₂ hθ₂
    have he : (circleLoopWinding w hw : ℝ)=
        (circleLoopWinding u huc : ℝ)+(circleLoopWinding u huc : ℝ) := by
      rw [h₁,h₂]
      change (2*θ 1-2*θ 0)/(2*Real.pi)=(θ 1-θ 0)/(2*Real.pi)+(θ 1-θ 0)/(2*Real.pi)
      ring
    exact ⟨circleLoopWinding u huc,by exact_mod_cast he⟩

def regularCurveDirection (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hr : ∀ t,deriv γ t≠0) :
    C(unitInterval,Circle) := ⟨fun t => unitComplexDirection (deriv γ t.1) (hr _),
      unitComplexDirection_continuous ((hγ.continuous_deriv (by simp)).comp continuous_subtype_val)
        (fun t => hr t.1)⟩

theorem regularCurveDirection_closed {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    {ω : ℂ} (hp : ∀ t,γ (t+1)=γ t+ω) (hr : ∀ t,deriv γ t≠0) :
    regularCurveDirection γ hγ hr 1=regularCurveDirection γ hγ hr 0 := by
  have hd : deriv γ 1=deriv γ 0 := by
    have hh := congrArg (fun f : ℝ → ℂ => deriv f 0) (funext hp)
    simpa only [deriv_comp_add_const,deriv_add_const,zero_add] using hh
  apply Circle.ext
  change deriv γ 1/(‖deriv γ 1‖ : ℂ)=deriv γ 0/(‖deriv γ 0‖ : ℂ)
  rw [hd]

/-- A regular simple one-period arc with a nonzero translation period has
even tangent winding, by the genuine secant homotopy to the period chord. -/
theorem essential_embedded_tangent_winding_even {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    {ω : ℂ} (hω : ω≠0) (hp : ∀ t,γ (t+1)=γ t+ω) (hr : ∀ t,deriv γ t≠0)
    (hi : ∀ t h : ℝ,h∈Ioo (0 : ℝ) 1 → γ (t+h)≠γ t) :
    (circleLoopWinding (regularCurveDirection γ hγ hr) (regularCurveDirection_closed hγ hp hr) : ZMod 2)=0 := by
  rw [ZMod.intCast_eq_zero_iff_even,circleLoopWinding_even_iff_square_lift]
  exact essential_torus_tangent_closed_half_angle hγ hω hp hr hi

/-- A regular simple closed planar curve has odd tangent winding, as an
actual integer winding number, with no turning theorem assumed. -/
theorem planar_embedded_tangent_winding_odd {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ 1) (hr : ∀ t,deriv γ t≠0)
    (hi : ∀ t h : ℝ,h∈Ioo (0 : ℝ) 1 → γ (t+h)≠γ t) :
    (circleLoopWinding (regularCurveDirection γ hγ hr)
      (regularCurveDirection_closed hγ (ω:=0) (by simpa using hp) hr) : ZMod 2)=1 := by
  apply (zmod_two_cases _).resolve_left
  intro hzero
  have hev := ZMod.intCast_eq_zero_iff_even.mp hzero
  obtain ⟨u,hu,huc⟩ := (circleLoopWinding_even_iff_square_lift _ _).mp hev
  exact regular_planar_tangent_no_closed_half_angle hγ hp hr hi u hu huc

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.circleLoopWinding_even_iff_square_lift
#print axioms TwoAxisHelicoid.Paper.essential_embedded_tangent_winding_even
#print axioms TwoAxisHelicoid.Paper.planar_embedded_tangent_winding_odd
