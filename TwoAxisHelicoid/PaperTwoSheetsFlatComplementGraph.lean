import TwoAxisHelicoid.PaperTwoLocalSheetsStableSeparator
import TwoAxisHelicoid.PaperMorreySeparatorPhysicalGraph
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}



/-- A surface with two near-center pieces, one a regular cut disk, admits a
real graph entirely in its complement, with a quantitative height bound.
The construction uses no prior geometric information about the separator. -/
theorem actual_two_sheets_flat_complement_graph (emb : IsClosedEmbedding Y)
    (reg : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    (minim : ∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {c : E3} {R B a tol : ℝ} (ap : 0<a) (nearfar : 3*a<B) (outer : B<R) (tp : 0<tol)
    (tr : ∀ q : M,dist (coordinateToEuclidean (Y q)) c=R → ∃ p : M,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ, ⟪coordinateToEuclidean
        (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),c-coordinateToEuclidean (Y q)⟫≠0)
    (V : TopologicalSpace.Opens M) (insideV : MapsTo (coordinateToEuclidean ∘ Y) V (ball c R))
    (edge : ∀ m ∈ frontier (V : Set M), coordinateToEuclidean (Y m)∈sphere c R)
    (D : closedBall (0:ℂ) 1 ≃ₜ closure (V : Set M))
    (interiorV : ∀ z, z.val∈ball (0:ℂ) 1 ↔ (D z).val∈V)
    {p₁ p₂ : M} (p₁in : p₁∈V) (p₂out : p₂∉V)
    (first : coordinateToEuclidean (Y p₁)∈ball c a) (second : coordinateToEuclidean (Y p₂)∈ball c a)
    (path : ∀ p∈(V : Set M),Joined p₂ p)
    {L s r : ℝ} (Lp : 0<L) (rp : 0<r) (room : 4*r<s) (roof : 3*a+2*L≤B-tol)
    (fit : 3*s≤2*L) (inR : s≤L) (tilt : (2*universalStableCurvatureConstant/L)*s≤1/2) :
    ∃ (n : E3) (G : normalReferencePlane n → E3),G 0∈ball c (3*a) ∧ ‖n‖=1 ∧
      ∀ u∈ball (0:normalReferencePlane n) r,G u∉range (coordinateToEuclidean ∘ Y) ∧
        (normalReferencePlane n).orthogonalProjectionOnto (G u-G 0)=u ∧
        ContDiffAt ℝ ∞ G u ∧ |⟪n,G u-G 0⟫|≤(2*universalStableCurvatureConstant/L)*s^2 := by
  obtain ⟨_,_,_,h,γ,_,bd,q,Q,morrey,ext,core,harm,inΩ,whole,hit⟩ :=
    actual_two_sheet_disk_stable_separator emb reg minim ap nearfar outer tp tr V insideV edge D
      interiorV p₁in p₂out first second path
  obtain ⟨_,n,G,_,_,close,unit,spec⟩ := morrey_separator_produces_physical_graph h.smooth
    h.mem_positive h.flat morrey ext core harm whole Lp rp room roof fit inR tilt bd hit
  refine ⟨n,G,close,unit,?_⟩
  intro u hu
  obtain ⟨⟨z,hz,eq⟩,right,sm,slab⟩ := spec u hu
  exact ⟨eq ▸ (inΩ z (ball_subset_closedBall hz)).2,right,sm,slab⟩
end
end TwoAxisHelicoid.Paper
