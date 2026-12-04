import TwoAxisHelicoid.PaperTangentWedgeSecants
import TwoAxisHelicoid.TwoAxisSingularConicalWedge
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
import TwoAxisHelicoid.TwoAxisGlobalNormalAndThirdAxis

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace

private def xyzPlaneHeight : (Fin 3 → ℝ) ≃L[ℝ] (ℂ × ℝ) := by
  let P := (spatialGraphProjection 0 1).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
  have xy (v : Fin 3 → ℝ) : P v = (⟨v 0,v 1⟩,v 2) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [P,spatialGraphProjection]
    · rfl
  apply LinearEquiv.toContinuousLinearEquiv
  apply LinearEquiv.ofBijective P.toLinearMap
  constructor
  · intro v w eq
    change P v = P w at eq
    rw [xy,xy] at eq
    ext j
    fin_cases j
    · exact congrArg (fun p : ℂ × ℝ => p.1.re) eq
    · exact congrArg (fun p : ℂ × ℝ => p.1.im) eq
    · exact congrArg Prod.snd eq
  · rintro ⟨z,t⟩
    refine ⟨![z.re,z.im,t],?_⟩
    change P _ = _
    rw [xy]
    rfl

private theorem frame_apply_graph (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (z : ℂ) (h : ℝ) :
    (surfaceCartesianEquiv.trans (T.trans xyzPlaneHeight))
      (coordinateToEuclidean (T.symm ![z.re,z.im,h])) = (z,h) := by
  simp only [ContinuousLinearEquiv.trans_apply,surfaceCartesian_toEuclidean,T.apply_symm_apply]
  apply Prod.ext
  · apply Complex.ext <;> simp [xyzPlaneHeight,spatialGraphProjection]
  · rfl

/-- Singular points in the curved wedge give a uniform lower bound, along
actual ambient secants, for one real linear functional on physical space. -/
theorem physical_secants_of_graph_wedge {S : Set E3} (p : E3)
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {u : ℂ → ℝ}
    {D : ℂ →L[ℝ] ℝ} (zero : u 0 = 0) (diff : HasFDerivAt u D 0)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (wedge : ∀ z ∈ ball (0 : ℂ) r \ {0}, ∀ t : ℝ, |t| < α*‖z‖ →
       p + coordinateToEuclidean (T.symm ![z.re,z.im,u z+t]) ∉ S) :
    ∃ (f : E3 →L[ℝ] ℝ) (C : ℝ), 0 < C ∧ ∀ᶠ y in 𝓝 p,
      y ∈ S → ‖y-p‖ ≤ C * |f (y-p)| := by
  let A := surfaceCartesianEquiv.trans (T.trans xyzPlaneHeight)
  let R := {v : ℂ × ℝ | p + A.symm v ∈ S}
  have test (z : ℂ) (hz : z ∈ ball (0 : ℂ) r \ {0}) (t : ℝ) (ht : |t| < α*‖z‖) :
      (z,u z+t) ∉ R := by
    change p + A.symm (z,u z+t) ∉ S
    rw [← show A (coordinateToEuclidean (T.symm ![z.re,z.im,u z+t])) = (z,u z+t) from
      frame_apply_graph T z _, A.symm_apply_apply]
    exact wedge z hz t ht
  obtain ⟨C,hC,localBound⟩ := tangent_secants_of_graph_wedge zero diff hr hα test
  let f := ((ContinuousLinearMap.snd ℝ ℂ ℝ) - D.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).comp A.toContinuousLinearMap
  have lim : Tendsto (fun y : E3 => A (y-p)) (𝓝 p) (𝓝 0) := by
    have c : Continuous (fun y : E3 => A (y-p)) := by fun_prop
    simpa only [sub_self,map_zero] using (c.continuousAt (x := p)).tendsto
  refine ⟨f,(‖A.symm.toContinuousLinearMap‖+1)*C,by positivity,?_⟩
  filter_upwards [lim.eventually localBound] with y h hy
  have mem : A (y-p) ∈ R := by simpa [R] using hy
  have direct := h mem
  have reverse : ‖y-p‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A (y-p)‖ := by
    simpa using A.symm.toContinuousLinearMap.le_opNorm (A (y-p))
  have grow := mul_le_mul_of_nonneg_left direct (norm_nonneg A.symm.toContinuousLinearMap)
  change ‖y-p‖ ≤ (‖A.symm.toContinuousLinearMap‖+1)*C*|(A (y-p)).2 - D (A (y-p)).1|
  nlinarith [reverse.trans grow,mul_nonneg hC.le (abs_nonneg ((A (y-p)).2-D (A (y-p)).1))]

/-- At every nonzero singular point of an actual blowdown, an ambient
linear projection separates all sufficiently short singular secants.
The unit normal and the one-sided curvature estimate are constructed
from the geometric hypotheses. -/
theorem raw_blowdown_singular_secants (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∃ (f : E3 →L[ℝ] ℝ) (C : ℝ), 0 < C ∧ ∀ᶠ y in 𝓝 x₀,
      y ∈ S → ‖y-x₀‖ ≤ C * |f (y-x₀)| := by
  obtain ⟨N,cont,unit,orth⟩ := paper_surface_exists_continuous_unit_normal s
  obtain ⟨r,T,u,y,α,hr,_,hα,_,zero,reg,_,_,_,avoid⟩ :=
    singular_set_avoids_conical_wedge paper_unconditional_one_sided_disk_estimate s cont unit orth
      a shrinks hfiner A blowup regular hits outside hx₀_S hx₀_ne
  exact physical_secants_of_graph_wedge x₀ T zero
    ((reg 0 (mem_ball_self hr)).1.differentiableAt (by simp)).hasFDerivAt hr hα avoid

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_secants_of_graph_wedge
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_singular_secants
