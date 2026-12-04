import TwoAxisHelicoid.PaperIsolatedAxialSeparatorAnchors
import TwoAxisHelicoid.PaperRawAnchoredSeparatorExhaustion
import TwoAxisHelicoid.PaperMorreyHeightExponentialDisks
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
/-- Strictly increasing intrinsic radii are available along the original
spatial ultrafilter on the actual homothetic surfaces. In particular all
original regular charts retain their locally uniform convergence. -/
theorem isolated_axial_plane_yields_same_filter_height_exponential_separator_disks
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
      (¬∃ v:E3,‖v‖=1 ∧ ∀ y∈A.leaf x,∀ w∈A.tangentPlane y,inner ℝ (coordinateToEuclidean w) v=0) ∧
      ∃ (C:Set E3) (k:ℕ→ℕ),IsCompact C ∧ C⊆{v:E3|0 < inner ℝ v m} ∧
        Tendsto k (l:Filter ℕ) atTop ∧ ∀ᶠ j in (l:Filter ℕ),
          ∃ (Y:PhysicalStableHeightDisk (innerSL ℝ m)) (p:cm1OpenDisk 1),
            Y.X p∈C ∧ (∀ z∈cm1OpenDisk 1,Y.X z∉range (fun w:s.carrier=>a j • coordinateToEuclidean (s.position w))) ∧
            IsCompact {z|riemannianEDistOf Y.heightMetric p z≤ENNReal.ofReal (3*((k j:ℝ)+1))} ∧
            ∃ (F:ℂ→cm1OpenDisk 1) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F),F 0=p ∧
              ∀ b:ℝ,0≤b → b<(k j:ℝ)+1 → IsCompact {z|riemannianEDistOf (localPullMetric Y.heightMetric F loc) 0 z≤ENNReal.ofReal b} := by
  obtain ⟨m,x,axis,reg,side,nf,K,y,z,kc,conn,sub,yk,zk,_,margin⟩:=isolated_axial_plane_gives_compact_single_leaf_separator_anchors
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth flat
  have ks:K⊆L \ S:=sub.trans (A.leaf_subset_regular reg)
  have um:‖m‖=1:=by rcases axis with rfl|rfl;exact flat.1;simpa using flat.1
  obtain ⟨C,compact,inside,disks⟩:=raw_single_compact_anchors_give_exhausting_morrey_separators
    s horizontal vertical finer shrinks A kc conn ks (fun y hy=>regular y (ks hy).2) (fun y hy=>hits y (ks hy).1)
    N nc unit orth (fun y hy=>(side y (sub hy)).2) um axis (fun y hy=>(side y (sub hy)).1) yk zk margin
  obtain ⟨_,_,_,_,_,_,_,emptyDisks⟩:=disks ∅ isCompact_empty (empty_subset _)
  obtain ⟨j,ρ,_,sep⟩:=emptyDisks.exists
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,z',pin⟩:=sep
  obtain ⟨_,point⟩:=pin
  have non:C.Nonempty:=⟨_,point⟩
  let T:=innerSL ℝ m
  have fact (y:E3):T y=inner ℝ y m:=by change inner ℝ m y=inner ℝ y m;exact real_inner_comm _ _
  have cone:{v:E3|0<T v}={v:E3|0 < inner ℝ v m}:=by ext v;simp only [mem_ofPred_eq,fact]
  have normT:‖T‖≤1:=by simp only [T,innerSL_apply_norm,um,le_refl]
  refine ⟨m,x,axis,reg,side,nf,C,?_⟩
  obtain ⟨k,grows,large⟩ := diverging_diagonal_of_eventually_each finer
    (fun (k j:ℕ)=>∃ (Y:PhysicalStableHeightDisk T) (p:cm1OpenDisk 1),
      Y.X p∈C ∧ (∀ z∈cm1OpenDisk 1,Y.X z∉range (fun w:s.carrier=>a j • coordinateToEuclidean (s.position w))) ∧
      IsCompact {z|riemannianEDistOf Y.heightMetric p z≤ENNReal.ofReal (3*((k:ℝ)+1))} ∧
      ∃ (F:ℂ→cm1OpenDisk 1) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F),F 0=p ∧
        ∀ b:ℝ,0≤b → b<(k:ℝ)+1 → IsCompact {z|riemannianEDistOf (localPullMetric Y.heightMetric F loc) 0 z≤ENNReal.ofReal b})
    (by
      intro k
      obtain ⟨E,ec,ei,extract⟩:=anchored_morrey_separator_has_height_exponential_disks T normT compact non
        (cone ▸ inside) (by positivity : 0<(k:ℝ)+1)
      obtain ⟨c,r,b,tol,_,whole,clip,late⟩:=disks E ec (cone ▸ ei)
      filter_upwards [late] with j row
      obtain ⟨ρ,bounds,sep⟩:=row
      exact extract ((closedBall_subset_closedBall bounds.2.le).trans (cone ▸ whole))
        (fun y hy=>clip (Or.inr hy)) (fun y hy=>clip (Or.inl hy)) sep)
  exact ⟨k,compact,inside,grows,large⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_axial_plane_yields_same_filter_height_exponential_separator_disks
