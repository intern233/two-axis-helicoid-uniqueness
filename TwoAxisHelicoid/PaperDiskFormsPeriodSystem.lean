import TwoAxisHelicoid.PaperContinuousLocalPrimitivePeriods
import TwoAxisHelicoid.AbelianIntegralDevelopment
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section
def primitivePeriodSystemOfDisks {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (A:HolomorphicCoefficientDisks M) (compat:A.compatibleOneForm):LocalComplexPrimitiveSystem M M where
  domain:=A.primitives.domain
  open_domain:=A.primitives.domain_isOpen
  index:=id
  cover:=A.primitives.mem_domain
  primitive i y:=A.localIntegral i (chartAt ℂ i y)
  overlap _ _ _ inside:=A.primitive_overlap_germ compat inside


end
end TwoAxisHelicoid.Paper
