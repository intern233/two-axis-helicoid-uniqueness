import TwoAxisHelicoid.PaperActualFixedCenterPair
import TwoAxisHelicoid.PaperEveryFixedPhysicalPathInARegularFlatLevelHasUniformActualSeededNormalLifts
import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Two different nearby sheets in the actual fixed normal fiber over a
double point simultaneously lift both paths starting there. All four
material arms remain in any required slab. No closing or common sheet
ordering of the two arms is assumed. -/
theorem any_two_regular_flat_paths_based_at_a_true_double_point_have_simultaneous_material_lifts_from_two_distinct_common_seeds
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){y:E3}(level:inner ℝ y m=c)
    (double:HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L y)
    (β:Bool→C(unitInterval,E3))(base:∀k,β k 0=y)(plane:∀k t,inner ℝ (β k t) m=c ∧ β k t ∉S)
    {ε:ℝ}(ep:0<ε):
    let Z:=fun i(p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∀ᶠ i in (l:Filter ℕ),∃p q:s.carrier,p≠q ∧ ∃b d:ℝ,b≠d ∧ Z i p=y+b • m ∧ Z i q=y+d • m ∧
      ∀k:Bool,∃G F:C(unitInterval,s.carrier),∃u v:C(unitInterval,ℝ),G 0=p ∧ F 0=q ∧
        ∀t,|u t| < ε ∧ |v t| < ε ∧ Z i (G t)=β k t+u t • m ∧ Z i (F t)=β k t+v t • m := by
  intro Z
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let get:=actual_original_normal_fibers_lift_any_prescribed_physical_path_of_one_regular_flat_level s _
    nc unit orth finer A regular hits outside flat
  obtain ⟨d0,h0,f0⟩:=get (β false) (plane false) ε ep
  obtain ⟨d1,h1,f1⟩:=get (β true) (plane true) ε ep
  let n:=euclideanUnitChartNormal (A.patches y double.1).position 0
  have nsign:m=n ∨ m= -n:=A.given_normal_eq_chart_sign double.1 flat.1 (flat.2.2.2 y double.1 level y (A.mem_leaf_self y))
  obtain marks:=A.double_sheet_gives_fixed_center_hits nc unit orth finer regular hits outside double.1 double
    (min d0 d1) (lt_min h0 h1)
  filter_upwards [marks,f0,f1] with i mark left right
  obtain ⟨p,q,b,d,bd,bp,dp,eqp,eqq⟩:=mark
  obtain ⟨x,z,xz,xp,zp,Xp,Xq⟩:∃x z:ℝ,x≠z ∧ |x| < min d0 d1 ∧ |z| < min d0 d1 ∧
      Z i p=y+x • m ∧ Z i q=y+z • m := by
    rcases nsign with sn|sn
    · exact ⟨b,d,bd.ne,bp,dp,by rw [sn];exact eqp,by rw [sn];exact eqq⟩
    · exact ⟨-b,-d,fun h=>bd.ne (neg_injective h),by simpa only [abs_neg] using bp,by simpa only [abs_neg] using dp,
        by simpa only [sn,neg_smul,smul_neg,neg_neg] using eqp,by simpa only [sn,neg_smul,smul_neg,neg_neg] using eqq⟩
  have mn:m≠0:=by intro zero; have hm:=flat.1;rw [zero,norm_zero] at hm;norm_num at hm
  have distinct:p≠q:=by
    rintro rfl
    exact xz ((smul_left_injective ℝ mn) (add_left_cancel (Xp.symm.trans Xq)))
  have emb:IsClosedEmbedding (Z i):=(Homeomorph.smulOfNeZero (a i) (A.positive i).ne').isClosedEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have lift(k:Bool)(p:s.carrier)(h:ℝ)(hs:|h| < min d0 d1)(eq:Z i p=y+h • m):
      ∃G:C(unitInterval,s.carrier),∃u:C(unitInterval,ℝ),G 0=p ∧ ∀t,|u t| < ε ∧ Z i (G t)=β k t+u t • m := by
    have hit:β k 0+h • m∈range (Z i):=⟨p,by rw [base k];exact eq⟩
    obtain ⟨u,u0,track⟩:∃u:C(unitInterval,ℝ),u 0=h ∧ ∀t,|u t| < ε ∧ β k t+u t • m∈range (Z i):=by
      cases k
      · exact left h (hs.trans_le (min_le_left _ _)) hit
      · exact right h (hs.trans_le (min_le_right _ _)) hit
    choose G hg using fun t=>(track t).2
    have continuous:Continuous G:=emb.isEmbedding.continuous_iff.mpr (((β k).continuous.add (u.continuous.smul (continuous_const (y:=m)))).congr
      (fun t=>(hg t).symm))
    refine ⟨⟨G,continuous⟩,u,emb.injective ?_,fun t=>⟨(track t).1,hg t⟩⟩
    change Z i (G 0)=Z i p
    rw [hg 0,base,u0,eq]
  refine ⟨p,q,distinct,x,z,xz,Xp,Xq,?_⟩
  intro k
  obtain ⟨G,u,g0,hu⟩:=lift k p x xp Xp
  obtain ⟨F,v,f0,hv⟩:=lift k q z zp Xq
  exact ⟨G,F,u,v,g0,f0,fun t=>⟨(hu t).1,(hv t).1,(hu t).2,(hv t).2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_two_regular_flat_paths_based_at_a_true_double_point_have_simultaneous_material_lifts_from_two_distinct_common_seeds
