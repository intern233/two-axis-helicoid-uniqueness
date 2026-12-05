import TwoAxisHelicoid.PaperCoreOrNormalizedFirstMergerAcrossTheExactUnitSphere
import TwoAxisHelicoid.PaperRawBlowdownSingularDimension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

def PhysicalFirstMergerSequence.subsequence {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}
    (D:PhysicalFirstMergerSequence s core a)(f:ℕ→ℕ)(fg:Tendsto f atTop atTop):
    PhysicalFirstMergerSequence s core (a ∘ f):=
  ⟨fun i=>D.positive (f i),D.shrinks.comp fg,D.point ∘ f,D.attach ∘ f,
    D.escapes.comp fg,D.collapsed.comp fg,fun i=>D.exactOpen (f i),fun i=>D.joinedClosed (f i),
    fun i=>D.unit (f i),fun i=>D.atBoundary (f i),fun i=>D.curvature (f i),fun i=>D.radial (f i)⟩

/-- A raw blowdown at the exact first reconnection radius. The attachment
marks converge along the scale sequence itself to an actual support point. -/
structure FirstMergerRawBlowdown (s:PaperSurface)(core:s.carrier)(a:ℕ→ℝ) where
  marks:PhysicalFirstMergerSequence s core a
  P:Set E3
  L:Set E3
  l:Ultrafilter ℕ
  atlas:BlowdownRegularAtlas s a l P L
  finer:(l:Filter ℕ)≤atTop
  origin:(0:E3)∈P
  pClosed:IsClosed P
  lClosed:IsClosed L
  inside:P⊆L
  dimension:dimH P≤1
  singular:∀x∈P,∀U∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U ∧
    C<surfaceCurvatureScale (fun w=>a i • s.position w) q
  regular:∀x∉P,∃U∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U→
    surfaceCurvatureScale (fun w=>a i • s.position w) q≤C
  hits:∀x∈L,∀U∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U
  outside:∀x∉L,∃U∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉U
  x:E3
  xunit:‖x‖=1
  supported:x∈L
  converges:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (marks.attach i))) atTop (𝓝 x)

theorem original_core_access_or_real_first_merger_raw_blowdown (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃a:ℕ→ℝ,Nonempty (FirstMergerRawBlowdown s core a):=by
  intro X
  rcases original_core_access_or_normalized_first_reconnection_at_exact_unit_sphere s core with yes|⟨a,⟨D⟩⟩
  · exact Or.inl yes
  right
  let Z:=fun i=>a i • X (D.attach i)
  have unit:∀i,Z i∈sphere 0 1:=fun i=>mem_sphere_zero_iff_norm.mpr (D.unit i)
  obtain ⟨x,xu,g,ga,mark⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq unit
  let G:=D.subsequence g ga.tendsto_atTop
  obtain ⟨h,P,L,l,hi,pc,lc,origin,inside,finer,sing,reg,hits,out,⟨A⟩,dim⟩:=
    paper_raw_blowdown_singular_dimension s (a ∘ g) G.positive G.shrinks
  let F:=G.subsequence h hi.tendsto_atTop
  have cv:Tendsto (fun i=>((a ∘ g) ∘ h) i • X (F.attach i)) atTop (𝓝 x):=mark.comp hi.tendsto_atTop
  have xl:x∈L:=by
    by_contra miss
    obtain ⟨U,nb,absent⟩:=out _ miss
    obtain ⟨i,near,away⟩:=((cv.eventually nb).and absent).exists
    exact away (F.attach i) near
  exact ⟨_,⟨⟨F,P,L,l,A,finer,origin,pc,lc,inside,dim,sing,reg,hits,out,x,mem_sphere_zero_iff_norm.mp xu,xl,cv⟩⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_access_or_real_first_merger_raw_blowdown

