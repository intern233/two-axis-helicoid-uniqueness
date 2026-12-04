import TwoAxisHelicoid.PaperSingleCompactPieceHalfturn
import TwoAxisHelicoid.PaperCompactInNormalRayBall

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A single leaf on either open side of the plane containing the two
original axes is disjoint from its half-turn about the third axis. -/
theorem two_axis_single_leaf_on_side_of_axial_plane_disjoint_third_halfturn
    (s:PaperSurface) (horizontal:∀ u:ℝ, (![u,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ u:ℝ, (![0,0,u]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ p,‖N p‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y)
    {m:E3} (um:‖m‖=1) (axis:m=coordinateToEuclidean ![0,1,0] ∨ m= -coordinateToEuclidean ![0,1,0])
    (side:∀ z∈A.leaf x,0 < inner ℝ z m) :
    Disjoint (A.leaf x) (halfTurnY_E3 '' A.leaf x) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨y,hy,rfl⟩
  obtain ⟨γ,all⟩ := (A.leaf_isPathConnected x).joinedIn y hy _ hz
  let K:=range γ
  have sub:K⊆A.leaf x:=by rintro _ ⟨t,rfl⟩;exact all t
  have kc:IsCompact K:=isCompact_range γ.continuous
  have kn:IsPreconnected K:=(isConnected_range γ.continuous).isPreconnected
  have rr:K⊆L \ S:=sub.trans (A.leaf_subset_regular reg)
  obtain ⟨T,r,Tp,_,rT,contains⟩:=compact_strict_halfspace_subset_ball_on_normal_ray kc
    ⟨y,γ.source_mem_range⟩ um (fun z h=>side z (sub h))
  have axial:∃ v:ℝ, |v|=T ∧ T • m=coordinateToEuclidean ![0,v,0] := by
    rcases axis with rfl|rfl
    · refine ⟨T,abs_of_pos Tp,?_⟩
      rw [←map_smul]
      congr 1
      ext i
      fin_cases i <;> simp
    · refine ⟨-T,by rw [abs_neg,abs_of_pos Tp],?_⟩
      rw [smul_neg,←map_smul,←map_neg]
      congr 1
      ext i
      fin_cases i <;> simp
  obtain ⟨v,av,center⟩:=axial
  rw [center] at contains
  exact two_axis_single_compact_piece_in_axial_ball_has_no_rotated_pair s horizontal vertical finer shrinks
    A kc kn rr (fun z h=>regular z (rr h).2) (fun z h=>hits z (rr h).1)
    N nc unit orth (fun z h=>single z (sub h)) (av.symm ▸ rT) contains γ.source_mem_range γ.target_mem_range

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axis_single_leaf_on_side_of_axial_plane_disjoint_third_halfturn
