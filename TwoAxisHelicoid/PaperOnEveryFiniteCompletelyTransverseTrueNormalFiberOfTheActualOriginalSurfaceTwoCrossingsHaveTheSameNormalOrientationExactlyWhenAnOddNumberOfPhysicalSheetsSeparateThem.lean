import TwoAxisHelicoid.PaperAnyFiniteOrderedFiberInWhichTwoEqualOrientedCrossingsAlwaysTrapAnotherHitHasOddOpenRankPreciselyWhenTheEndpointOrientationsAgree
import TwoAxisHelicoid.PaperTwoDistinctNormalFiberCrossingsOnOneOrientedOriginalSheetTrapAnActualOppositelyOrientedSheetInTheirOpenTransverseHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem two_actual_hits_of_a_finite_transverse_physical_normal_fiber_have_equal_orientations_exactly_when_the_entire_open_material_fiber_between_them_has_odd_cardinality
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    (y m:E3){p q:s.carrier}{lo hi:ℝ}(lt:lo<hi):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let ν:=fun v:s.carrier=>inner ℝ m (N (coordinateToEuclidean (s.position v)))
    let E:={h:ℝ|h∈Ioo lo hi ∧ y+h • m∈range X}
    X p=y+lo • m → X q=y+hi • m → (∀h∈Icc lo hi,∀v:s.carrier,X v=y+h • m → ν v≠0) → E.Finite →
      (0<ν p*ν q ↔ Odd (Nat.card E)):=by
  classical
  intro X ν E start finish angle small
  have inj:Injective X:=(Homeomorph.smulOfNeZero a ap.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  let K:={h:ℝ|h∈Icc lo hi ∧ y+h • m∈range X}
  have lower:lo∈K:=⟨⟨le_rfl,lt.le⟩,p,start⟩
  have upper:hi∈K:=⟨⟨lt.le,le_rfl⟩,q,finish⟩
  let pick:=fun h:ℝ=>if mbr:h∈K then Classical.choose mbr.2 else p
  have law(h:ℝ)(mbr:h∈K):X (pick h)=y+h • m:=by
    dsimp only [pick]
    rw [dite_eq_left mbr]
    exact Classical.choose_spec mbr.2
  have init:pick lo=p:=inj ((law _ lower).trans start.symm)
  have last:pick hi=q:=inj ((law _ upper).trans finish.symm)
  let flag:=fun h:ℝ=>decide (0<ν (pick h))
  have flagLaw(u v:ℝ)(hu:u∈K)(hv:v∈K):flag u=flag v ↔ 0<ν (pick u)*ν (pick v):=by
    have nu:=angle u hu.1 _ (law u hu)
    have nv:=angle v hv.1 _ (law v hv)
    rcases lt_or_gt_of_ne nu with pu|pu <;> rcases lt_or_gt_of_ne nv with pv|pv
    · simp [flag,pu.not_gt,pv.not_gt,mul_pos_of_neg_of_neg pu pv]
    · simp [flag,pu.not_gt,pv,(mul_neg_of_neg_of_pos pu pv).not_gt]
    · simp [flag,pu,pv.not_gt,(mul_neg_of_pos_of_neg pu pv).not_gt]
    · simp [flag,pu,pv,mul_pos pu pv]
  have middle(u:ℝ)(hu:u∈K)(v:ℝ)(hv:v∈K)(uv:u<v)(same:flag u=flag v):∃x∈K,u<x ∧ x<v:=by
    have positive:=(flagLaw _ _ hu hv).mp same
    obtain ⟨w,h,hb,hw,_⟩:=two_distinct_material_hits_in_one_transverse_normal_fiber_with_the_same_orientation_force_an_oppositely_oriented_hit_strictly_between_their_actual_heights s normal ap (y:=y) (n:=m) (p:=pick u) (q:=pick v) uv.ne (law u hu) (law v hv) positive
      (fun w h inside hit=>by rw [min_eq_left uv.le,max_eq_right uv.le] at inside;exact angle _ ⟨hu.1.1.trans inside.1.le,inside.2.le.trans hv.1.2⟩ w hit)
    rw [min_eq_left uv.le,max_eq_right uv.le] at hb
    exact ⟨h,⟨⟨hu.1.1.trans hb.1.le,hb.2.le.trans hv.1.2⟩,w,hw⟩,hb⟩
  have equal:{h:ℝ|h∈Ioo lo hi ∧ h∈K}=E:=by
    ext h
    change (h∈Ioo lo hi ∧ h∈Icc lo hi ∧ y+h • m∈range X) ↔ h∈Ioo lo hi ∧ y+h • m∈range X
    exact ⟨fun g=>⟨g.1,g.2.2⟩,fun g=>⟨g.1,⟨g.1.1.le,g.1.2.le⟩,g.2⟩⟩
  have eq:=whenever_two_equal_crossing_signs_force_an_intermediate_hit_a_finite_ordered_open_fiber_has_odd_cardinality_exactly_when_its_two_endpoint_signs_agree K flag lo hi lt lower upper middle (equal ▸ small)
  rw [equal] at eq
  have orient:=flagLaw lo hi lower upper
  rw [init,last] at orient
  exact orient.symm.trans eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_actual_hits_of_a_finite_transverse_physical_normal_fiber_have_equal_orientations_exactly_when_the_entire_open_material_fiber_between_them_has_odd_cardinality
