import TwoAxisHelicoid.PaperArbitrarilyLargeUnreferencedOriginalConjugateSpreadOnEitherFiniteGapFace
import TwoAxisHelicoid.PaperRawSingularHeightsExactlyFlatLevels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A one-sided upper bound for finite limiting differences between any
two original samples on the same punctured physical plane. -/
def OriginalAxialCompanionSpreadBoundedOnPlane (s:PaperSurface)(a:ℕ→ℝ)(l:Ultrafilter ℕ)
    (Y:s.carrier→RawSpatialCoordinates)(S:Set E3)(m:E3)(c:ℝ):Prop:=
  ∃T:ℝ,∀(q z:E3),q≠c • m→z≠c • m→inner ℝ q m=c→inner ℝ z m=c→q∉S→z∉S→
    ∀(p w:ℕ→s.carrier),Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q)→
      Tendsto (fun j=>a j • coordinateToEuclidean (s.position (w j))) (l:Filter ℕ) (𝓝 z)→
      ∀u:ℝ,Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (w j))) m)
        (l:Filter ℕ) (𝓝 u)→u≤T

/-- Bounded pairwise original companion spread on all nonzero singular
planes rules out every internal gap. Consequently the *whole* physical
singular set is connected and the singular heights form one interval. -/
theorem original_companion_spread_bounds_on_nonzero_planes_force_a_connected_singular_axis
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (bounds:∀c:ℝ,c≠0→c • m∈S→OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m c):
    OrdConnected {t:ℝ|t • m∈S} ∧ IsConnected S:=by
  let J:Set ℝ:={t|t • m∈S}
  obtain ⟨closed,org,spatial,_⟩:=raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A
    blowup regular hits outside axis fp conf
  have interval:OrdConnected J:=by
    constructor
    intro x hx y hy t middle
    by_contra missing
    have xt:x<t:=lt_of_le_of_ne middle.1 (fun eq=>missing (eq ▸ hx))
    have ty:t<y:=lt_of_le_of_ne middle.2 (fun eq=>missing (eq ▸ hy))
    obtain ⟨lo,hi,fin,loS,hiS,_,_,tinside⟩:=real_height_between_closed_obstructions_has_finite_gap (K:=J) closed hx hy xt ty missing
    have endpt:∃c:ℝ,c≠0 ∧ c∈J ∧ (c=lo ∨ c=hi):=by
      by_cases nz:lo=0
      · exact ⟨hi,fun eq=>by linarith [tinside.1,tinside.2],hiS,Or.inr rfl⟩
      · exact ⟨lo,nz,loS,Or.inl rfl⟩
    obtain ⟨c,nz,cS,face⟩:=endpt
    obtain ⟨T,bound⟩:=bounds c nz cS
    obtain ⟨u,large,q,z,qa,za,qc,zc,qr,zr,p,w,pq,wz,cv⟩:=
      raw_finite_gap_forces_unbounded_unreferenced_pairwise_original_companion_differences s horizontal vertical
        finer shrinks A blowup regular hits outside hs normal hS no axis fp conf missing fin K Y R ck rc ru ro companion c face T
    exact (not_le_of_gt large) (bound q z qa za qc zc qr zr p w pq wz u cv)
  refine ⟨interval,?_⟩
  rw [spatial]
  have conn:IsConnected J:=⟨⟨0,org⟩,interval.isPreconnected⟩
  exact conn.image _ (continuous_id.smul continuous_const).continuousOn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_companion_spread_bounds_on_nonzero_planes_force_a_connected_singular_axis
