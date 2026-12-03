import TwoAxisHelicoid.OriginalSurfaceSchwarz
import TwoAxisHelicoid.PuncturedHeightInverseExterior

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bornology
open scoped Topology ComplexConjugate

theorem conjugation_tendsto_exterior : Tendsto (conj : ℂ→ℂ) (cobounded ℂ) (cobounded ℂ) := by
  intro V hV
  obtain ⟨r,_,inside⟩ := hasBasis_cobounded_norm.mem_iff.mp hV
  change ∀ᶠ w in cobounded ℂ, conj w∈V
  filter_upwards [eventually_cobounded_le_norm (E:=ℂ) r] with w hw
  exact inside (show r≤‖conj w‖ from (norm_conj w).symm ▸ hw)

private theorem half_turn_fixed_iff_axes (x : Fin 3 → ℝ) :
    x=halfTurnZ x ↔ x 0=0 ∧ x 1=0 := by
  constructor
  · intro h
    have a := congrFun h 0
    have b := congrFun h 1
    change x 0= -x 0 at a
    change x 1= -x 1 at b
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    funext i
    fin_cases i <;> simp [halfTurnZ,a,b]

/-- The full real rays in the normalized height plane parametrize exactly
the physical vertical axis on the cofinal collar. -/
theorem real_height_line_is_physical_axis {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} (injX : Function.Injective X) (E : PuncturedComplexEnd M)
    {H K : ℂ → ℂ} (kt : Tendsto K (cobounded ℂ) (𝓝[≠] 0))
    (right : ∀ᶠ w in cobounded ℂ, H (K w)=w)
    (physical : ∀ᶠ w in cobounded ℂ, X (E.coord.symm (K (conj w)))=halfTurnZ (X (E.coord.symm (K w)))) :
    ∀ᶠ w in cobounded ℂ, w.im=0 ↔ X (E.coord.symm (K w)) 0=0 ∧ X (E.coord.symm (K w)) 1=0 := by
  have target : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have c := conjugation_tendsto_exterior
  filter_upwards [physical,right,c.eventually right,kt.eventually target,(kt.comp c).eventually target] with w sym eq eqc hw hcw
  rw [←half_turn_fixed_iff_axes]
  constructor
  · intro hi
    have real : conj w=w := Complex.ext rfl (by simp [hi])
    rwa [real] at sym
  · intro fixed
    have eqK := E.coord.symm.injOn hcw hw (injX (sym.trans fixed.symm))
    have real := eqc.symm.trans ((congrArg H eqK).trans eq)
    have im := congrArg Complex.im real
    simp only [conj_im] at im
    linarith

end TwoAxisHelicoid.Paper
