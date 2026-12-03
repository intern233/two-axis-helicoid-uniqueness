import TwoAxisHelicoid.PaperContinuousLocalPrimitivePeriods
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace LocalComplexPrimitiveSystem
variable {M ι:Type*} [TopologicalSpace M] (A:LocalComplexPrimitiveSystem M ι)

def comap {B:Type*} [TopologicalSpace B] (g:C(B,M)):LocalComplexPrimitiveSystem B ι where
  domain i:=g ⁻¹' A.domain i
  open_domain i:=(A.open_domain i).preimage g.continuous
  index:=A.index ∘ g
  cover x:=A.cover (g x)
  primitive i:=A.primitive i ∘ g
  overlap i j x h:=g.continuous.continuousAt.eventually (A.overlap i j (g x) h)

theorem comap_increment {B:Type*} [TopologicalSpace B] (g:C(B,M)) (p:C(ℝ,B)) (s t:ℝ):
    (A.comap g).pathIncrement p s t=A.pathIncrement (g.comp p) s t:=by
  obtain ⟨f,hf⟩:=A.exists_development (g.comp p) (g.comp p).continuous 0
  rw [A.increment_of_development (g.comp p) hf,(A.comap g).increment_of_development p (f:=f) hf]

def rectangleRow (r:ℝ):C(ℝ,ℝ×ℝ):=⟨fun t=>(r,t),continuous_const.prodMk continuous_id⟩
def rectangleColumn (t:ℝ):C(ℝ,ℝ×ℝ):=⟨fun r=>(r,t),continuous_id.prodMk continuous_const⟩

/-- Additive Stokes law for a continuous rectangle in a space with
locally compatible primitives. No smoothness of the rectangle is needed. -/
theorem rectangle_increment (G:C(ℝ×ℝ,M)) (r s u v:ℝ):
    A.pathIncrement (G.comp (rectangleRow s)) u v-A.pathIncrement (G.comp (rectangleRow r)) u v=
      A.pathIncrement (G.comp (rectangleColumn v)) r s-A.pathIncrement (G.comp (rectangleColumn u)) r s:=by
  obtain ⟨f,hf⟩:=A.exists_development G G.continuous (r,u)
  rw [A.increment_of_development _ (A.development_comp hf (rectangleRow s).continuous),
    A.increment_of_development _ (A.development_comp hf (rectangleRow r).continuous),
    A.increment_of_development _ (A.development_comp hf (rectangleColumn v).continuous),
    A.increment_of_development _ (A.development_comp hf (rectangleColumn u).continuous)]
  change (f (s,v)-f (s,u))-(f (r,v)-f (r,u))=(f (s,v)-f (r,v))-(f (s,u)-f (r,u))
  abel
end LocalComplexPrimitiveSystem
end
end TwoAxisHelicoid.Paper
