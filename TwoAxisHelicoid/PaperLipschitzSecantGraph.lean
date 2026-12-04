import TwoAxisHelicoid.Vendor.Plateau.Topology.MetricSpace.LipschitzExtension
import TwoAxisHelicoid.PaperRawSingleSingularProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology
open scoped NNReal

/-- Extend the inverse of the physical projection to one Lipschitz
graph over the entire real axis, keeping the scalar coordinate equal
to the parameter even away from the original set. -/
theorem entire_lipschitz_graph_of_single_projection {U:Set E3} (ne:U.Nonempty)
    (f:E3→L[ℝ]ℝ) (fn:f≠0) {C:ℝ} (Cp:0<C) (inj:InjOn f U)
    (estimate:∀ x∈U,∀ y∈U,‖y-x‖≤C*|f (y-x)|) :
    ∃ (γ:ℝ→E3) (K:ℝ≥0),LipschitzWith K γ ∧ LeftInverse f γ ∧
      (∀ x∈U,γ (f x)=x) ∧ U=γ '' (f '' U) := by
  classical
  let : Nonempty U:=ne.to_subtype
  let project (u:U):=f u.val
  let poi:=invFun project
  have ip : Injective project := by
    intro x y eq
    exact Subtype.ext (inj x.property y.property eq)
  have back : LeftInverse poi project := leftInverse_invFun ip
  let g (t:ℝ):E3:=(poi t).val
  have gl : LipschitzOnWith ⟨C,Cp.le⟩ g (range project) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change dist (poi (project x)).val (poi (project y)).val≤C*dist (f x.val) (f y.val)
    rw [back,back,dist_eq_norm,Real.dist_eq,←map_sub]
    exact estimate _ y.property _ x.property
  obtain ⟨G,L,lip,agree⟩ := gl.exists_lipschitz_extension
  have orig (x:E3) (hx:x∈U) : G (f x)=x := by
    let h:U:=⟨x,hx⟩
    rw [←agree (show f x∈range project from ⟨h,rfl⟩)]
    change (poi (project h)).val=h.val
    rw [back]
  obtain ⟨u,un⟩ : ∃ u:E3,f u≠0 := by
    by_contra! h
    apply fn
    ext x
    exact h x
  let w:=(f u)⁻¹ • u
  have one : f w=1 := by simp [w,un]
  let V:ℝ→L[ℝ]E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  let γ (t:ℝ):=G t + (t-f (G t)) • w
  have h1 := LipschitzWith.id.sub (f.lipschitzWith.comp lip)
  have h2 := lip.add (V.lipschitzWith.comp h1)
  have hγ : LipschitzWith _ γ := h2
  have inv (x) : f (γ x)=x := by
    simp [γ,one]
  have hx (x) (xU:x∈U) : γ (f x)=x := by simp [γ,orig x xU]
  refine ⟨γ,_,hγ,inv,hx,?_⟩
  ext x
  constructor
  · intro h
    exact ⟨f x,⟨x,h,rfl⟩,hx x h⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rwa [hx _ hy]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.entire_lipschitz_graph_of_single_projection
