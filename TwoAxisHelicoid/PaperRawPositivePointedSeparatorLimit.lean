import TwoAxisHelicoid.PaperRawAxialAllHeightsExhaustingPhysicalDisks
import TwoAxisHelicoid.PaperExhaustingClosedHeightBalls
import TwoAxisHelicoid.PaperExhaustingHeightBallGaussianLower
import TwoAxisHelicoid.PaperPointedPhysicalDiskCompactness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Topology Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Actual same-filter convergence of the pointed separating immersions in
the final isolated axial blowdown case, with pointwise strict halfspace
positivity in the physical limit. -/
theorem raw_isolated_axial_plane_yields_positive_pointed_physical_limit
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
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (flat:IsFlatBlowdownPlane A (coordinateToEuclidean ![0,1,0]) 0) :
    ∃ (m x:E3), (m=coordinateToEuclidean ![0,1,0] ∨ m= -coordinateToEuclidean ![0,1,0]) ∧
      x∈L \ S ∧ (∀ y∈A.leaf x,0 < inner ℝ y m ∧ ¬HasDoubleNormalSheets s N a l S L y) ∧
      (¬∃ k:E3,‖k‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) k=0) ∧
      ({y:E3|inner ℝ y m=0}⊆closure (A.leaf x)) ∧
      (∀ t:ℝ,0<t → ∃ y∈A.leaf x,inner ℝ y m=t) ∧
      ∃ (C:Set E3) (Y:ℕ→PhysicalClosedHeightDisk (innerSL ℝ m)) (p:ℕ→cm1OpenDisk 1),
        IsCompact C ∧ C⊆{v:E3|0 < inner ℝ v m} ∧ (∀ j,(Y j).X (p j)∈C) ∧
        (∀ᶠ j in (l:Filter ℕ),∀ z∈cm1OpenDisk 1,(Y j).X z∉range (fun w:s.carrier=>a j • coordinateToEuclidean (s.position w))) ∧
        (∀ E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} → ∀ᶠ j in (l:Filter ℕ),
          ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉E) ∧
        ∃ Z : ℂ → E3,
          TendstoLocallyUniformly (fun j => (Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j)) Z (l : Filter ℕ) ∧
          ∀ z, 0 < inner ℝ (Z z) m := by
  obtain ⟨m,x,sign,reg,side,nf,full,heights,C,Y,p,kc,inside,anchor,avoid,escape⟩ :=
    raw_isolated_axial_plane_yields_full_height_leaf_and_exhausting_closed_disks
      s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth flat
  have ne : C.Nonempty := ⟨_,anchor 0⟩
  let T := innerSL ℝ m
  have um : ‖m‖=1 := by
    rcases sign with r | r <;> rw [r] <;> simpa using flat.1
  have hT : ‖T‖ ≤ 1 := by
    apply ((innerSL ℝ).le_opNorm m).trans
    rw [um,mul_one]
    exact norm_innerSL_le ℝ
  have ci : C⊆{y:E3|0<T y} := by
    simpa only [T,innerSL_apply_apply,real_inner_comm m] using inside
  have esc (K:Set E3) (hk:IsCompact K) (hi:K⊆{y:E3|0<T y}) := escape K hk (by
    simpa only [T,innerSL_apply_apply,real_inner_comm m] using hi)
  obtain ⟨Z,lim,positive⟩ := pointed_exponential_disks_have_positive_limit hT l
    (fun j => (Y j).toPhysicalStableHeightDisk) p kc ci (.of_forall anchor) (by
      intro R rp
      obtain ⟨κ,hκ,cv⟩ := exhausting_closed_disks_have_uniform_height_ball_gaussian_lower_bound
        (l:Filter ℕ) hT Y esc p kc ne ci anchor rp.le
      have cb := exhausting_closed_disks_have_compact_height_balls (l:Filter ℕ) hT Y esc p
        kc ne ci anchor (show 0≤3*R by positivity)
      exact ⟨κ,hκ,cb.and cv⟩)
  exact ⟨m,x,sign,reg,side,nf,full,heights,C,Y,p,kc,inside,anchor,avoid,escape,Z,lim,
    fun z => by simpa only [T,innerSL_apply_apply,real_inner_comm m] using positive z⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axial_plane_yields_positive_pointed_physical_limit
