import TwoAxisHelicoid.ComplexEndCompactification
import TwoAxisHelicoid.OnePointComplexInversion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Topology
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

/-- The ordinary Riemann sphere, with its two actual rational charts. -/
def SpinRiemannSphere:=OnePoint ℂ
namespace SpinRiemannSphere
instance topology:TopologicalSpace SpinRiemannSphere:=inferInstanceAs (TopologicalSpace (OnePoint ℂ))
instance t2:T2Space SpinRiemannSphere:=inferInstanceAs (T2Space (OnePoint ℂ))
instance compact:CompactSpace SpinRiemannSphere:=inferInstanceAs (CompactSpace (OnePoint ℂ))
instance connected:ConnectedSpace SpinRiemannSphere:=inferInstanceAs (ConnectedSpace (OnePoint ℂ))

def finite (z:ℂ):SpinRiemannSphere:=OnePoint.some z
def infinity:SpinRiemannSphere:=OnePoint.infty
def inversion:SpinRiemannSphere ≃ₜ SpinRiemannSphere:=onePointComplexInversion
def plane:OpenPartialHomeomorph SpinRiemannSphere ℂ:=finiteOnePointChart (OpenPartialHomeomorph.refl ℂ)
def pole:OpenPartialHomeomorph SpinRiemannSphere ℂ:=inversion.toOpenPartialHomeomorph.trans plane

theorem plane_finite (z:ℂ):plane (finite z)=z:=rfl
theorem plane_inverse (z:ℂ):plane.symm z=finite z:=rfl
theorem pole_inverse (z:ℂ):pole.symm z=inversion (finite z):=rfl
theorem plane_source (p:SpinRiemannSphere):p∈plane.source ↔ p≠infinity:=by
  change p∈OnePoint.some '' (univ:Set ℂ) ↔ p≠OnePoint.infty
  rw [image_univ]
  exact OnePoint.ne_infty_iff_exists.symm
theorem finite_inversion {z:ℂ} (nz:z≠0):inversion (finite z)=finite z⁻¹:=onePointComplexInv_coe nz
theorem inversion_zero:inversion (finite 0)=infinity:=onePointComplexInv_zero
theorem inversion_infty:inversion infinity=finite 0:=onePointComplexInv_infty
theorem pole_source (p:SpinRiemannSphere):p∈pole.source ↔ p≠finite 0:=by
  change (p∈univ ∧ inversion p∈plane.source) ↔ _
  rw [and_iff_right (mem_univ _),plane_source,←inversion_zero,inversion.injective.ne_iff]
theorem charts_cross (z:ℂ):pole (plane.symm z)=z⁻¹ ∧ plane (pole.symm z)=z⁻¹:=by
  change plane (inversion (finite z))=z⁻¹ ∧ plane (inversion (finite z))=z⁻¹
  by_cases h:z=0
  · subst z;rw [inversion_zero,inv_zero];exact ⟨rfl,rfl⟩
  · rw [finite_inversion h,plane_finite];exact ⟨rfl,rfl⟩

instance charts:ChartedSpace ℂ SpinRiemannSphere where
  atlas:={c | c=plane ∨ c=pole}
  chartAt:=OnePoint.rec pole (fun _=>plane)
  mem_chart_source p:=by
    cases p using OnePoint.rec with
    | infty=>exact (pole_source _).mpr (OnePoint.infty_ne_coe _)
    | coe z=>exact (plane_source _).mpr (OnePoint.coe_ne_infty z)
  chart_mem_atlas p:=by
    cases p using OnePoint.rec with
    | infty=>exact Or.inr rfl
    | coe z=>exact Or.inl rfl

instance riemann: IsManifold Cp ω SpinRiemannSphere := by
  apply isManifold_of_contDiffOn
  intro e d he hd z hz
  have dom:z∈(e.symm.trans d).source:=hz.1
  change ContDiffWithinAt ℂ ω (e.symm.trans d) _ z
  apply ContDiffAt.contDiffWithinAt
  rcases he with rfl|rfl <;> rcases hd with rfl|rfl
  · apply (contDiffAt_id (n:=ω) (𝕜:=ℂ)).congr_of_eventuallyEq
    filter_upwards [plane.open_target.mem_nhds dom.1] with u hu using plane.right_inv hu
  · have ne:z≠0:=fun h=>(pole_source _).mp dom.2 (congrArg finite h)
    apply (contDiffAt_id.inv ne).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun u=>(charts_cross u).1)
  · have ne:z≠0:=by
      intro h
      subst z
      exact (plane_source _).mp dom.2 inversion_zero
    apply (contDiffAt_id.inv ne).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun u=>(charts_cross u).2)
  · apply (contDiffAt_id (n:=ω) (𝕜:=ℂ)).congr_of_eventuallyEq
    filter_upwards [pole.open_target.mem_nhds dom.1] with u hu using pole.right_inv hu

theorem plane_maximal:plane∈IsManifold.maximalAtlas Cp ω SpinRiemannSphere:=IsManifold.subset_maximalAtlas (Or.inl rfl : plane∈atlas ℂ SpinRiemannSphere)
theorem pole_maximal:pole∈IsManifold.maximalAtlas Cp ω SpinRiemannSphere:=IsManifold.subset_maximalAtlas (Or.inr rfl : pole∈atlas ℂ SpinRiemannSphere)

end SpinRiemannSphere
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.riemann
