import TwoAxisHelicoid.PaperDoublePointOnEverySphere
import TwoAxisHelicoid.PaperDistinctFlatLeavesParallel
import TwoAxisHelicoid.PaperNegativeHarmonicDiskForcesSingleSheet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

/-- If all genuine double leaves are planar in an isolated-origin two-axis blowdown, they are parallel. At least one complete punctured plane through the origin consists entirely of real moving-normal double points for the same ultrafilter. -/
theorem isolated_origin_flat_double_leaves_force_full_double_plane_through_zero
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
    (flat:∀ x,HasDoubleNormalSheets s N a l S L x→∃ n:E3,‖n‖=1 ∧
      ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) n=0):
    ∃ n:E3,‖n‖=1 ∧
      (∀ y,HasDoubleNormalSheets s N a l S L y→A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ S) ∧
      ∀ y:E3,inner ℝ y n=0→y∉S→HasDoubleNormalSheets s N a l S L y := by
  have spheres:=isolated_origin_forces_double_point_on_every_sphere s horizontal vertical finer shrinks A iso regular hits outside N nc unit orth
  obtain ⟨x,_,dx⟩:=spheres 1 zero_lt_one
  obtain ⟨n,un,xn⟩:=flat x dx
  have cs:S.Countable:=(countable_singleton (0:E3)).mono iso
  have px:=raw_one_flat_leaf_fills_its_plane finer A regular hits outside dx.1 un xn (cs.mono inter_subset_left)
  have planes(y:E3)(dy:HasDoubleNormalSheets s N a l S L y):A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ S:=by
    obtain ⟨m,um,ym⟩:=flat y dy
    have py:=raw_one_flat_leaf_fills_its_plane finer A regular hits outside dy.1 um ym (cs.mono inter_subset_left)
    exact A.full_affine_leaves_share_plane_orientation iso un um px py
  refine ⟨n,un,planes,?_⟩
  intro y yn ns
  let C:=S ∪ {z:E3|HasDoubleNormalSheets s N a l S L z}
  have closed:IsClosed C:=closed_singular_or_double_normal_sheets finer A.closedS A.closedL
  suffices y∈closure C by
    rw [closed.closure_eq] at this
    exact this.resolve_left ns
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  obtain ⟨w,wn,dw⟩:=spheres (ε/2) (half_pos ep)
  let h:=inner ℝ w n
  let z:=y+h • n
  have scalar:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have plane:inner ℝ z n=h:=by simp only [z,inner_add_left,real_inner_smul_left,yn,scalar,zero_add,mul_one]
  have inC:z∈C:=by
    by_cases sing:z∈S
    · exact Or.inl sing
    · have zy:z∈A.leaf w:=by rw [planes w dw];exact ⟨plane,sing⟩
      exact Or.inr ((A.double_sheet_equiv_throughout_actual_leaf nc unit orth finer regular hits outside zy).mp dw)
  refine ⟨z,inC,?_⟩
  have bound:|h|≤‖w‖:=by simpa only [h,un,mul_one] using abs_real_inner_le_norm w n
  have met:dist y z=|h|:=by
    rw [dist_comm,dist_eq_norm]
    simp only [z,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one]
  rw [met]
  exact bound.trans_lt (wn.trans_lt (half_lt_self ep))

end TwoAxisHelicoid.Paper
