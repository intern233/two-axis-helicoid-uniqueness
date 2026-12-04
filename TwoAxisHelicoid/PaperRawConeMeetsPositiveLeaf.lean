import TwoAxisHelicoid.PaperRawNormalAxisPlaneCoordinates
import TwoAxisHelicoid.PaperNormalPlaneProjectionEstimates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology Manifold RealInnerProductSpace

/-- Every positive circular cone about the normal axis meets the
actual one-sided leaf. The axis and the punctured support plane are
obtained from the original blowdown. -/
theorem raw_original_axis_every_positive_cone_meets_leaf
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
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    (P:E3→L[ℝ]ℂ)(pm:P m=0)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|){d:ℝ}(dp:0<d):
    ∃y∈A.leaf m,inner ℝ y m=d*‖P y‖ ∧ P y≠0:=by
  obtain ⟨_,_,side,_,_,_,contact,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨X,emb,rangeX,_,_⟩:=raw_normal_original_axis_global_plane_coordinates s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat
  rw [raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat] at rangeX
  have conn:IsPreconnected (A.leaf m):=rangeX ▸ isPreconnected_range emb.continuous
  let F(v:E3):=inner ℝ v m-d*‖P v‖
  have cf:Continuous F:=(continuous_id.inner continuous_const).sub (continuous_const.mul P.continuous.norm)
  have high:0<F m:=by simp [F,pm,flat.1]
  let E:=normalReferencePlaneCoordinates flat.1
  let w:E3:=E (1:ℂ)
  have flatw:inner ℝ w m=0:=(normalReferencePlane_mem m _).mp (E 1).property
  have nw:‖w‖=1:=by change ‖E (1:ℂ)‖=1;rw [E.norm_map,norm_one]
  have pw:0<‖P w‖:=by have bd:=split w;rw [nw,flatw,abs_zero,add_zero] at bd;linarith
  have low:F w<0:=by dsimp only [F];rw [flatw,zero_sub];exact neg_neg_of_pos (mul_pos dp pw)
  have wc:w∈closure (A.leaf m):=contact flatw
  obtain ⟨q,hq,hql⟩:=mem_closure_iff_nhds.mp wc {z:E3|F z<0} ((isOpen_lt cf continuous_const).mem_nhds low)
  have hzero:(0:ℝ)∈F '' A.leaf m:=(conn.image F cf.continuousOn).ordConnected.out
    (mem_image_of_mem _ hql) (mem_image_of_mem _ (A.mem_leaf_self m)) ⟨(show F q<0 from hq).le,high.le⟩
  obtain ⟨v,vl,e⟩:=hzero
  have eq:inner ℝ v m=d*‖P v‖:=sub_eq_zero.mp e
  refine ⟨v,vl,eq,fun pn=>?_⟩
  rw [pn,norm_zero,mul_zero] at eq
  exact (side v vl).1.ne' eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_every_positive_cone_meets_leaf
