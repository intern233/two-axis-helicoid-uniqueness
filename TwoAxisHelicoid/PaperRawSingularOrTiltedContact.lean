import TwoAxisHelicoid.PaperSecondaryContactTilt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- The secondary cap contains either a singular unit marked direction or
a regular unit marked direction with a genuinely tilted tangent plane. -/
theorem raw_isolated_axes_secondary_blowdown_singular_or_tilted_contact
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

    : ∃(m:E3)(κ:ℝ)(ρ:ℕ→ℝ),(m=e1 ∨ m=e3) ∧ IsFlatBlowdownPlane A m 0 ∧ 0<κ ∧ κ<1 ∧
      (∀i,0<ρ i) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∃(j φ:ℕ→ℕ)(u:Ultrafilter ℕ)(S₁ L₁:Set E3),
      let b(k:ℕ):=a (j (φ k))/ρ (φ k)
      ∃B:BlowdownRegularAtlas s b u S₁ L₁,Tendsto j atTop atTop ∧ StrictMono φ ∧ (∃z∈S₁,z≠0) ∧
        Tendsto b atTop (𝓝 0) ∧ (u:Filter ℕ)≤atTop ∧ 0∈S₁ ∧ IsClosed L₁ ∧ IsFlatBlowdownPlane B m 0 ∧ (∃v∈L₁,‖v‖=1 ∧ κ ≤ inner ℝ v m ∧
          (v∈S₁ ∨ ((∀u∈B.tangentPlane v,inner ℝ (coordinateToEuclidean u) (m-κ • v)=0) ∧
            ∃u∈B.tangentPlane v,inner ℝ (coordinateToEuclidean u) m≠0))) ∧
        (∃μ:ℝ,0<μ ∧ ∀z∈S₁,μ*‖z‖ ≤ |inner ℝ z m|) ∧
        (∀x∈S₁,∀V∈𝓝 x,∀K:ℝ,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V ∧
          K<surfaceCurvatureScale (fun q=>b k • s.position q) p) ∧
        (∀x∉S₁,∃V∈𝓝 x,∃H:ℝ,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V →
          surfaceCurvatureScale (fun q=>b k • s.position q) p≤H) ∧
        (∀x∈L₁,∀V∈𝓝 x,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V) ∧
        (∀x∉L₁,∃V∈𝓝 x,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∉V):=by
  classical
  obtain ⟨m,κ,ρ,axis,flat,kp,k1,rp,rs,j,ψ,u,S₁,L₁,B,jl,mono,sing,sh,fu,zs,cl,plane,⟨v,vL,vn,upper,mark⟩,gap,bl,bd,ht,off⟩:=
    raw_isolated_axes_secondary_singular_blowdown_with_conical_tangent s horizontal vertical finer shrinks A iso blowup regular hits outside
  refine ⟨m,κ,ρ,axis,flat,kp,k1,rp,rs,j,ψ,u,S₁,L₁,B,jl,mono,sing,sh,fu,zs,cl,plane,⟨v,vL,vn,upper,?_⟩,gap,bl,bd,ht,off⟩
  by_cases vr:v∈S₁
  · exact Or.inl vr
  · exact Or.inr ⟨mark vr,B.conical_contact_has_tilt horizontal vertical fu bd off axis flat.1 vn (kp.trans_le upper) kp ⟨vL,vr⟩ (mark vr)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axes_secondary_blowdown_singular_or_tilted_contact
