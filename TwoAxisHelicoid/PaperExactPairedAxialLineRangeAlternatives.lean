import TwoAxisHelicoid.PaperPhysicalAxialGapHasPairedFiniteConjugateEnds
import TwoAxisHelicoid.PaperTrueAxialConjugateCoordinateRangeDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology RealInnerProductSpace
/-- Every actual generic axial line has exactly two possible conjugate
ranges. In the finite alternative its two endpoints are symmetric, occur
on different ends of the line, and have simultaneous weighted tilt collapse. -/
theorem HasPairedAxialConjugateSections.exact_line_range_alternatives
    {Z:Type*}[TopologicalSpace Z]{X ν:Z→E3}{V:Z→ℝ}{m:E3}{v₀:ℝ}{I B:Set ℝ}
    (data:HasPairedAxialConjugateSections X ν V m v₀ I B) {c:ℝ}(ci:c∈I)(cb:c∉B):
∃p:(fun w:Z=>inner ℝ (X w) m) ⁻¹' {c},X p.val=c • m ∧
          let K:=connectedComponent p
          let v:=fun q:K=>V q.val.val
          let Y:=fun q:K=>X q.val.val
          let n:=fun q:K=>ν q.val.val
          let w:=fun q:K=>(1+‖Y q‖)*‖coordinateToEuclidean (surfaceCartesianEquiv (n q) ⨯₃ surfaceCartesianEquiv m)‖
          (∃g:ℝ ≃ₜ K,IsClosedEmbedding (Y ∘ g) ∧ IsProperMap (Y ∘ g)) ∧
          ∃e:K ≃ₜ K,Involutive e ∧
            (∀q:K,Y (e q)=trueMaterialAxisHalfTurn m (Y q) ∧ n (e q)= -trueMaterialAxisHalfTurn m (n q) ∧ v (e q)+v q=2*v₀) ∧
            (Surjective v ∨ ∃d>0,range v=Ioo (v₀-d) (v₀+d) ∧
              ∀R ε δ:ℝ,0<ε→0<δ→∃q:K,|v q-(v₀+d)|<δ ∧ |v (e q)-(v₀-d)|<δ ∧ R<‖Y q‖ ∧
                ‖Y (e q)‖=‖Y q‖ ∧ w q<ε ∧ w (e q)<ε):=by
  obtain ⟨p,ax,embedding,convex,proper,e,sq,moves,both⟩:=data c ci cb
  refine ⟨p,ax,?_⟩
  intro K v Y n w
  refine ⟨proper,e,sq,moves,?_⟩
  let q₀:K:=⟨p,mem_connectedComponent⟩
  have odd(q:K):v (e q)+v q=2*v₀:=(moves q).2.2
  have a:v₀∈range v:=by
    rcases le_total (v q₀) v₀ with low|high
    · exact convex.ordConnected.out (mem_range_self q₀) (mem_range_self (e q₀)) ⟨low,by linarith [odd q₀]⟩
    · exact convex.ordConnected.out (mem_range_self (e q₀)) (mem_range_self q₀) ⟨by linarith [odd q₀],high⟩
  rcases open_convex_conjugate_range_with_axial_reflection e v v₀ a embedding convex odd with full|⟨d,dp,rangeEq⟩
  · exact Or.inl (range_eq_univ.mp full)
  · refine Or.inr ⟨d,dp,rangeEq,?_⟩
    have lt:v₀-d<v₀+d:=by linarith
    have hit:v₀+d∈closure (range v):=by rw [rangeEq,closure_Ioo lt.ne];exact ⟨lt.le,le_rfl⟩
    have miss:v₀+d∉range v:=by rw [rangeEq];exact fun h=>lt_irrefl _ h.2
    have paired:=(both _ hit miss).2.2
    have eq:2*v₀-(v₀+d)=v₀-d:=by ring
    simpa only [eq] using paired
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasPairedAxialConjugateSections.exact_line_range_alternatives
