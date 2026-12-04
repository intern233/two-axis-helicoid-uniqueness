import TwoAxisHelicoid.ProperPlaneLineSides
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The entire positive normal ray of a plane in the open halfspace is a
proper line in the plane's own topology. There are global coordinates
in which the ray is the real line, with the logarithm of height as its
real coordinate. -/
theorem embedded_positive_normal_ray_straightens
    (X : ℂ → E3) (emb : Topology.IsEmbedding X) (m : E3) (unit : ‖m‖=1)
    (above : ∀ z, 0 < inner ℝ (X z) m)
    (ray : ∀ t : ℝ, 0 < t → t • m ∈ range X) :
    ∃ h : ℂ ≃ₜ ℂ,
      (∀ t : ℝ, X (h (t:ℂ)) = Real.exp t • m) ∧
      (∀ z : ℂ, X (h z) ∈ range (fun t : ℝ => t • m) ↔ z.im=0) := by
  choose f along using fun t : ℝ => ray (Real.exp t) (Real.exp_pos t)
  have cf : Continuous f := emb.continuous_iff.mpr (show Continuous (X ∘ f) by
    have eq : X ∘ f = fun t : ℝ => Real.exp t • m := funext along
    rw [eq]
    exact Real.continuous_exp.smul continuous_const)
  let g := fun z : ℂ => Real.log (inner ℝ (X z) m)
  have cg : Continuous g := (emb.continuous.inner continuous_const).log (fun z => (above z).ne')
  have ht (t : ℝ) : inner ℝ (t • m) m=t := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit]; ring
  have inv : LeftInverse g f := fun t => by change Real.log (inner ℝ (X (f t)) m)=t; rw [along,ht,Real.log_exp]
  obtain ⟨H,st⟩ := proper_plane_line_straightens f (inv.isClosedEmbedding cg cf)
  have move (t : ℝ) : X (H.symm (t:ℂ))=Real.exp t • m := by rw [← st t,H.symm_apply_apply,along]
  refine ⟨H.symm,move,?_⟩
  intro z
  constructor
  · rintro ⟨t,eq⟩
    change t • m = X (H.symm z) at eq
    have pos := above (H.symm z)
    rw [←eq,ht] at pos
    have point := move (Real.log t)
    rw [Real.exp_log pos,eq] at point
    have same := H.symm.injective (emb.injective point)
    rw [←same]
    simp
  · intro zero
    have real : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [zero])
    exact ⟨Real.exp z.re,real ▸ (move z.re).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_positive_normal_ray_straightens
