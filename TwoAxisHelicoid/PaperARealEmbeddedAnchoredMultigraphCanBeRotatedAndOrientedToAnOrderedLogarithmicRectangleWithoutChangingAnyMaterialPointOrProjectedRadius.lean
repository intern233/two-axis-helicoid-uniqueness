import TwoAxisHelicoid.PaperCurvatureBoundsOnlyNearASingleOrderedReferenceGraphForceArbitrarilyLargeAreaInALinearTrueIntrinsicBallOfTheOriginalSurface
import TwoAxisHelicoid.ThinSlabStackingAux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric Topology Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every embedded finite-turn graph admits a horizontal frame and a choice of
height sign in which the original material covers the standard angular rectangle
with strictly decreasing returns. Its angular translation preserves radial coordinates
and the absolute height of each original graph point. -/
theorem a_genuine_embedded_multigraph_has_an_ordered_standard_angular_presentation_with_the_same_material_and_absolute_heights
    {P : Type*} [TopologicalSpace P] {X : P→Fin 3→ℝ} (emb : Injective X)
    {κ : P→ℝ} {T : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {ψ : ℂ→P} {u : ℂ→ℝ}
    {r R α ε : ℝ} {N : ℕ}
    (G : AlmostFlatMultigraph X κ T ψ u r R α N ε)
    (inj : InjOn ψ (almostFlatLogRegion r R α N)) (sn : 0≤ε) (small : ε≤1/2) :
    let Ω := almostFlatLogRegion r R (-(2*Real.pi*(N:ℝ))) N
    let φ := α+2*Real.pi*(N:ℝ)
    let F := fun z : ℂ => z+(φ:ℂ)*I
    ∃ E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ), ∃ v : ℂ→ℝ,
      AlmostFlatMultigraph X κ E (ψ ∘ F) v r R (-(2*Real.pi*(N:ℝ))) N ε ∧
      (∀z,|v z|=|u (F z)|) ∧
      (∀z∈Ω,z+logarithmicGraphStep∈Ω → sublinearSepSeparation v z<0) ∧
      (∀z∈Ω,F z∈almostFlatLogRegion r R α N) := by
  intro Ω φ F
  let D := almostFlatLogRegion r R α N
  have re (z:ℂ) : (F z).re=z.re := by simp [F]
  have im (z:ℂ) : (F z).im=z.im+φ := by simp [F]
  have into (z:ℂ)(hz:z∈Ω) : F z∈D := by
    refine ⟨(re z).symm ▸ hz.1,(re z).symm ▸ hz.2.1,?_,?_⟩
    · rw [im];dsimp only [φ];linarith only [hz.2.2.1]
    · rw [im];dsimp only [φ];linarith only [hz.2.2.2]
  have fc : Continuous F := continuous_id.add continuous_const
  let V := fun z=>u (F z)
  let E := T.trans (pstarHorizRot φ)
  have gm : SublinearSepMinimalGraph u D := ⟨G.smooth,G.minimal,fun z hz => (G.gradient z hz).trans (by nlinarith only [pow_le_pow_left₀ sn small 2,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sn small 2) (Real.exp_pos (2*z.re)).le])⟩
  have vr := pstar_sublinearSep_rotate_graph φ gm
  have rot : AlmostFlatMultigraph X κ E (ψ ∘ F) V r R (-(2*Real.pi*(N:ℝ))) N ε := by
    refine ⟨fun v w=>(pstar_horiz_rot_orth φ _ _).trans (G.orthogonal v w),
      G.continuous.comp fc.continuousOn into,?_,fun z hz=>vr.smooth z (into z hz),
      fun z hz=>vr.minimal z (into z hz),?_,?_⟩
    · intro z hz
      change pstarHorizRot φ (T (X (ψ (F z))))=_
      rw [G.graph _ (into z hz)]
      simpa only [zero_add] using (pstar_log_graph_rotate u φ z).symm
    · intro z hz
      change fderiv ℝ (fun w => u (w+((φ:ℂ)*I))) z 1 ^ 2 + fderiv ℝ (fun w => u (w+((φ:ℂ)*I))) z I ^ 2 ≤ _
      rw [fderiv_comp_add_right]
      simpa only [re] using G.gradient _ (into z hz)
    · intro z hz
      simpa only [Function.comp_apply,re] using G.curvature _ (into z hz)
  have injF : Injective F := fun _ _ h=>add_right_cancel h
  have ig : InjOn (logarithmicGraph V) Ω := by
    intro z hz w hw eq
    apply injF
    apply inj (into z hz) (into w hw)
    apply emb
    apply E.injective
    exact (rot.graph z hz).trans (eq.trans (rot.graph w hw).symm)
  let H := {w:ℂ | w∈Ω ∧ w+logarithmicGraphStep∈Ω}
  have cv : Convex ℝ Ω := convex_almostFlatLogRegion _ _ _ _
  have cvh : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    refine ⟨cv hx.1 hy.1 ha hb hab,?_⟩
    have eq : a • (x+logarithmicGraphStep)+b • (y+logarithmicGraphStep)=a • x+b • y+logarithmicGraphStep := by
      simp only [smul_add]
      rw [add_add_add_comm,←add_smul,hab,one_smul]
    exact eq ▸ cv hx.2 hy.2 ha hb hab
  have sub : H ∪ (fun z => z+logarithmicGraphStep) '' H ⊆ Ω := by
    rintro z (h|⟨w,hw,rfl⟩)
    · exact h.1
    · exact hw.2
  have ct : ContinuousOn V Ω := fun z hz=>(rot.smooth z hz).continuousAt.continuousWithinAt
  rcases embedded_logarithmic_graph_sheet_order cvh.isPreconnected (ct.mono sub) (ig.mono sub) with up|down
  · refine ⟨E.trans utsMgHeightFlip,fun z=> -V z,almostFlatMultigraph_flip_sign rot,fun z=>abs_neg _,?_,into⟩
    intro z hz hs
    change -V (z+logarithmicGraphStep)-(-V z)<0
    linarith only [up z ⟨hz,hs⟩]
  · exact ⟨E,V,rot,fun _=>rfl,fun z hz hs=>sub_neg.mpr (down z ⟨hz,hs⟩),into⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_embedded_multigraph_has_an_ordered_standard_angular_presentation_with_the_same_material_and_absolute_heights
