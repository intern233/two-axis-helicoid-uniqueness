import TwoAxisHelicoid.PaperSpinRoundCircleIndices

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Bundle SpinClosedScalarLoops
open scoped Topology ContDiff Manifold BigOperators

theorem spinRoundCircle_inj (p : ℂ) {r : ℝ} (rp : 0<r) : Injective (spinRoundCircle p r) := by
  intro a b eq
  have equal : (r:ℂ)*orientationRay a=(r:ℂ)*orientationRay b := add_left_cancel eq
  have rays := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr rp.ne') equal
  exact orientationCircleHomeomorph.injective (Subtype.ext rays)

theorem spinRoundCircle_total (S : Finset ℂ) (p : ℂ) {r : ℝ} (rp : 0<r)
    (avoid : ∀ e∈S,‖p-e‖≠r) :
    (∑ e : S,wind (spinPlaneFactor (spinRoundCircle p r) (spinRoundCircle_avoids p rp avoid) e)) =
      ((S.filter (fun e=>‖p-e‖<r)).card:ℤ) := by
  classical
  simp_rw [spinRoundCircle_factor_index p rp avoid]
  change (∑ e∈S.attach,if ‖p-(e:ℂ)‖<r then (1:ℤ) else 0)=_
  rw [Finset.sum_attach S (fun e:ℂ=>if ‖p-e‖<r then (1:ℤ) else 0)]
  simp [Finset.sum_boole]

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel) {D : Finset ℂ} (sub : D⊆B.S)
variable (N : SpinDivisorNeighborhoods B.marks (B.evenDifferential sub).c)
variable (K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero))
variable (form : K.form false=B.differential D)
include form

/-- The boundary of a disk with an even number of branch values has an
embedded regular lift; its original spin value is determined by the
counts of all branch values and of the chosen divisor inside the disk. -/
theorem spin_of_disk_curve (p : ℂ) {r : ℝ} (rp : 0<r) (avoid : ∀ e∈B.S,‖p-e‖≠r)
    (even : Even ((B.S.filter (fun e=>‖p-e‖<r)).card)) :
    ∃ (u : C(OrientationCircle,B.Curve)) (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t:ℝ=>u (t:OrientationCircle)))
      (reg : ∀ t,surfaceCurveVelocity u t≠0), Injective u ∧ (∀ a,B.X (u a)=spinRoundCircle p r a) ∧
      surfaceCurveSpinValue _ K.square K.original_square u (sm.of_le (by simp)) reg =
        (((D.filter (fun e=>‖p-e‖<r)).card : ℤ)+1-((B.S.filter (fun e=>‖p-e‖<r)).card:ℤ)/2:ℤ)+(1:ZMod 2) := by
  let x := spinRoundCircle p r
  let away := spinRoundCircle_avoids p rp avoid
  have total := spinRoundCircle_total B.S p rp avoid
  have ev : Even (∑ e : B.S,wind (B.circleBranchFactor x away e)) := by
    change Even (∑ e : B.S,wind (spinPlaneFactor (spinRoundCircle p r) away e))
    rw [total]
    exact_mod_cast even
  obtain ⟨u,y,lift,read,sm,reg,inj⟩ := B.smooth_lift_even_base x away (spinRoundCircle_smooth p r) (spinRoundCircle_reg p rp) ev
  refine ⟨u,sm,reg,inj (spinRoundCircle_inj p rp),fun a=>(lift a).1,?_⟩
  have wind := B.winding_on_lift sub N K form x away ((spinRoundCircle_smooth p r).of_le (by simp))
    (spinRoundCircle_reg p rp) u y lift read (sm.of_le (by simp)) reg
  rw [wind]
  dsimp only [x] at *
  rw [spinRoundCircle_velocity_index p rp,spinRoundCircle_total D p rp (fun e he=>avoid e (sub he)),total]

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.spin_of_disk_curve
