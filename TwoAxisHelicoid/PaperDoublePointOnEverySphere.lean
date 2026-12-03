import TwoAxisHelicoid.PaperClosedDoubleOrSingularRadii
import TwoAxisHelicoid.PaperArbitrarySingleShellFiniteEnergy
import TwoAxisHelicoid.PaperInfiniteOriginalTiltFromNonflatLeaf
import TwoAxisHelicoid.PaperOriginalIsolatedBlowdownNonflatLeaf

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped Manifold ENNReal Topology

/-- If the original radial energy is infinite, every positive sphere meets the singular or genuinely double leaves of each of its blowdowns. -/
theorem infinite_original_energy_forces_singular_or_double_on_every_sphere
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) 
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (infinite:(s.physicalRiemannianArea.withDensity (fun p=>ENNReal.ofReal
      (regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position p)) (N p)))) univ=⊤)
    (r:ℝ) (rp:0<r):
    ∃ x:E3,‖x‖=r ∧ (x∈S ∨ HasDoubleNormalSheets s N a l S L x) := by
  apply singular_or_double_on_exact_sphere_from_thin_shells finer A.closedS A.closedL r
  intro δ dp
  by_contra none
  let u:ℝ:=(r+δ)/r
  have up:1<u:=(lt_div_iff₀ rp).mpr (by linarith)
  have same:u*r=r+δ:=div_mul_cancel₀ _ rp.ne'
  have reg(x:E3)(lo:r≤‖x‖)(hi:‖x‖≤u*r):x∉S:=fun bad=>none ⟨x,lo,hi.trans_eq same,Or.inl bad⟩
  have single(x:E3)(lo:r≤‖x‖)(hi:‖x‖≤u*r)(_ : x∈L):¬HasDoubleNormalSheets s N a l S L x:=
    fun bad=>none ⟨x,lo,hi.trans_eq same,Or.inr bad⟩
  have finite:=arbitrary_single_regular_annulus_forces_finite_original_radial_energy finer shrinks A regular hits outside N nc unit orth r u rp up reg single
  exact finite.ne infinite

/-- On every sphere around the unique possible blowdown singular point, a surface with two original straight axes actually has a moving-normal double point. -/
theorem isolated_origin_forces_double_point_on_every_sphere
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (r:ℝ) (rp:0<r):
    ∃ x:E3,‖x‖=r ∧ HasDoubleNormalSheets s N a l S L x := by
  obtain ⟨y,hy,nonflat⟩:=raw_isolated_origin_blowdown_has_nonflat_leaf s horizontal vertical a shrinks finer A iso regular outside
  have energy:=infinite_original_radial_energy_of_nonflat_blowdown_leaf finer shrinks A hy regular hits outside N nc unit orth nonflat
  obtain ⟨x,norm,bad|double⟩:=infinite_original_energy_forces_singular_or_double_on_every_sphere finer shrinks A regular hits outside N nc unit orth energy r rp
  · have zero:x=0:=iso bad
    rw [zero,norm_zero] at norm
    exact False.elim (rp.ne' norm.symm)
  · exact ⟨x,norm,double⟩

end TwoAxisHelicoid.Paper
