import TwoAxisHelicoid.PaperRawPolarSingularSetOnCoordinateAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- Every original isolated-origin blowdown has a further physical rescaling
with nonempty nonzero singular set confined to one and the same actual
coordinate axis. Every singular height produces a whole oriented flat plane. -/
theorem raw_isolated_axes_have_secondary_axial_singularity_structure
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)

    : ∃(m:E3)(ρ:ℕ→ℝ),(m=e1 ∨ m=e3) ∧ IsFlatBlowdownPlane A m 0 ∧
      (∀i,0<ρ i) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∃(j φ:ℕ→ℕ)(u:Ultrafilter ℕ)(S₁ L₁:Set E3),
      let b(k:ℕ):=a (j (φ k))/ρ (φ k)
      ∃B:BlowdownRegularAtlas s b u S₁ L₁,Tendsto j atTop atTop ∧ StrictMono φ ∧ (∃z∈S₁,z≠0) ∧
        Tendsto b atTop (𝓝 0) ∧ (u:Filter ℕ)≤atTop ∧ 0∈S₁ ∧ IsClosed L₁ ∧ IsFlatBlowdownPlane B m 0 ∧ (∃v∈L₁,‖v‖=1 ∧ 0 < inner ℝ v m) ∧
        (∀z∈S₁,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane B m (inner ℝ z m)) ∧
        (∀x∈S₁,∀V∈𝓝 x,∀K:ℝ,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V ∧
          K<surfaceCurvatureScale (fun q=>b k • s.position q) p) ∧
        (∀x∉S₁,∃V∈𝓝 x,∃H:ℝ,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V →
          surfaceCurvatureScale (fun q=>b k • s.position q) p≤H) ∧
        (∀x∈L₁,∀V∈𝓝 x,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V) ∧
        (∀x∉L₁,∃V∈𝓝 x,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∉V):=by
  obtain ⟨m,ρ,axis,flat,rp,rs,j,ψ,u,S₁,L₁,B,jl,mono,sing,sh,fu,zs,cl,plane,vL,⟨μ,mp,cone⟩,bl,bd,ht,off⟩:=
    raw_isolated_axes_force_secondary_nonzero_polar_singularity s horizontal vertical finer shrinks A iso blowup regular hits outside
  have axial:=raw_singular_polar_cone_reduces_to_coordinate_axis s horizontal vertical fu sh B bl bd ht off cl m axis plane mp cone
  exact ⟨m,ρ,axis,flat,rp,rs,j,ψ,u,S₁,L₁,B,jl,mono,sing,sh,fu,zs,cl,plane,vL,axial,bl,bd,ht,off⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axes_have_secondary_axial_singularity_structure

