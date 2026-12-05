import TwoAxisHelicoid.PaperEveryActualBadWeakChordArcBallHasANearbySmallerBadBallWithEveryNeighboringHalfScaleGoodAndGenuineCurvatureOnItsOwnDoubleScale
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- A collapsing spatial arc crossing growing intrinsic radii forces a
bad weak chord-arc scale on the original filter. Its surrounding good
half-scales extend to an unbounded multiple of that scale; both the
selected center and its large-curvature witness stay intrinsically close
to the original mark in the original macroscopic units. -/
theorem one_spatially_collapsing_actual_arc_with_growing_intrinsic_reach_has_bad_weak_chord_scales_whose_every_neighboring_half_scale_is_good_on_the_same_filter:
    ∃δ>0,δ<1/2 ∧ ∀(s:PaperSurface){a:ℕ→ℝ},(∀i,0<a i)→
      ∀{l:Filter ℕ},l≤atTop→∀(p:ℕ→s.carrier)(S e:ℕ→ℝ)(w:E3),Tendsto S l atTop→Tendsto e l (𝓝 0)→
      let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
      let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
      (∀ᶠ i in l,∃z:s.carrier,∃γ:Path (p i) z,(∀t:unitInterval,X i (γ t)∈ball w (e i)) ∧
        ∀b∈Icc (0:ℝ) (S i/2),∃t:unitInterval,riemannianEDistOf s.physicalInducedMetric (p i) (γ t)=ENNReal.ofReal (b/a i))→
      ∃(C r:ℕ→ℝ)(y v:ℕ→s.carrier),Tendsto C l atTop ∧ Tendsto r l (𝓝 0) ∧
        Tendsto (fun i=>C i*r i) l (𝓝 0) ∧ Tendsto (fun i=>d i (y i) (p i)) l (𝓝 0) ∧
        ∀ᶠ i in l,0<r i ∧ 1≤C i ∧ ¬OriginalWeakChordArcAt s (a i) δ (y i) (r i) ∧
          (∀x:s.carrier,d i x (y i)≤C i*r i→∀u>0,u≤r i/2→OriginalWeakChordArcAt s (a i) δ x u) ∧
          HasShortPhysicalPath (X i) (y i) (v i) (2*r i) ∧ d i (y i) (v i)≤2*r i ∧
          2/r i<surfaceCurvatureScale (fun q=>a i • s.position q) (v i) := by
  classical
  obtain ⟨δ,dp,ds,select⟩:=every_actual_bad_weak_chord_arc_ball_has_a_nearby_bad_ball_with_every_neighboring_half_scale_good_and_a_short_path_to_large_curvature_at_its_own_scale
  refine ⟨δ,dp,ds,?_⟩
  intro s a ap l finer p S e w SB eb X d arc
  let c:=fun k:ℕ=>(k:ℝ)+1
  let R:=fun k:ℕ=>(c k)⁻¹^2
  have cp(k:ℕ):0<c k:=by dsimp only [c];positivity
  have lower(k:ℕ):1≤c k:=by dsimp only [c];linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have rp(k:ℕ):0<R k:=sq_pos_of_pos (inv_pos.mpr (cp k))
  let req:=fun (k i:ℕ)(o:s.carrier×ℝ×s.carrier)=>
    let y:=o.1
    let r:=o.2.1
    let v:=o.2.2
    0<r ∧ r≤R k ∧ ¬OriginalWeakChordArcAt s (a i) δ y r ∧ d i y (p i)+2*c k*r≤2*(c k)⁻¹ ∧
      (∀x:s.carrier,d i x y≤c k*r→∀u>0,u≤r/2→OriginalWeakChordArcAt s (a i) δ x u) ∧
      HasShortPhysicalPath (X i) y v (2*r) ∧ d i y v≤2*r ∧ 2/r<surfaceCurvatureScale (fun q=>a i • s.position q) v
  have each(k:ℕ):∀ᶠ i in l,∃o,req k i o:=by
    have ep:0<δ*R k/2:=half_pos (mul_pos dp (rp k))
    filter_upwards [arc,eb.eventually_lt_const ep,SB.eventually_ge_atTop (2*R k)] with i ⟨z,γ,near,cross⟩ small fits
    have fail:¬OriginalWeakChordArcAt s (a i) δ (p i) (R k):=by
      intro good
      obtain ⟨t,time⟩:=cross (R k) ⟨(rp k).le,by linarith only [fits]⟩
      have base:X i (p i)∈ball w (e i):=by simpa only [Path.source] using near 0
      have entire:range γ⊆(X i) ⁻¹' ball (X i (p i)) (δ*R k):=by
        rintro _ ⟨u,rfl⟩
        have tri:=dist_triangle (X i (γ u)) w (X i (p i))
        rw [dist_comm w] at tri
        exact mem_ball.mpr (by linarith only [tri,mem_ball.mp (near u),mem_ball.mp base,small])
      have member:γ t∈connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) (δ*R k)) (p i):=(isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0,γ.source⟩ entire (mem_range_self t)
      have bd:=good (γ t) member
      rw [time] at bd
      exact bd.not_ge (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (half_le_self (rp k).le) (ap i).le))
    obtain ⟨y,r,pr,rr,bad,room,ng,v,path,vd,high⟩:=select s (ap i) (rp k) (cp k).le (p i) fail
    have eq:2*c k*R k=2*(c k)⁻¹:=by dsimp only [R];field_simp [(cp k).ne']
    exact ⟨(y,r,v),pr,rr,bad,room.trans_eq eq,ng,path,vd,high⟩
  obtain ⟨k,kg,success⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃o,req k i o) each
  let o:=fun i=>if h:∃v,req (k i) i v then h.choose else (p i,0,p i)
  have ok:∀ᶠ i in l,req (k i) i (o i):=success.mono (fun i h=>by dsimp only [o];split <;> rename_i w;exact w.choose_spec;exact False.elim (w h))
  let C:=fun i=>c (k i)
  let r:=fun i=>(o i).2.1
  let y:=fun i=>(o i).1
  let v:=fun i=>(o i).2.2
  have big:Tendsto C l atTop:=by
    apply tendsto_atTop_mono' _ _ (show Tendsto (fun i=>(k i:ℝ)) l atTop from tendsto_natCast_atTop_atTop.comp kg)
    exact Filter.Eventually.of_forall (fun _=>le_add_of_nonneg_right zero_le_one)
  have inv0:Tendsto (fun i=>(C i)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp big
  have sq0:Tendsto (fun i=>(C i)⁻¹^2) l (𝓝 0):=by simpa only [zero_pow (by norm_num : 2≠0)] using inv0.pow 2
  have dbl:Tendsto (fun i=>2*(C i)⁻¹) l (𝓝 0):=by simpa only [mul_zero] using inv0.const_mul 2
  have dn(i:ℕ)(u v:s.carrier):0≤d i u v:=mul_nonneg (ap i).le ENNReal.toReal_nonneg
  refine ⟨C,r,y,v,big,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sq0 (ok.mono fun _ q=>q.1.le) (ok.mono fun _ q=>q.2.1),?_,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dbl
    · exact ok.mono fun i q=>mul_nonneg (cp _).le q.1.le
    · filter_upwards [ok] with i q
      have bound:=q.2.2.2.1
      change d i (y i) (p i)+2*C i*r i≤2*(C i)⁻¹ at bound
      nlinarith only [bound,dn i (y i) (p i),mul_nonneg (cp (k i)).le q.1.le]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dbl (Filter.Eventually.of_forall fun i=>dn i _ _)
    filter_upwards [ok] with i q
    have bound:=q.2.2.2.1
    change d i (y i) (p i)+2*C i*r i≤2*(C i)⁻¹ at bound
    nlinarith only [bound,mul_nonneg (cp (k i)).le q.1.le]
  · exact ok.mono fun i q=>⟨q.1,lower _,q.2.2.1,q.2.2.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_spatially_collapsing_actual_arc_with_growing_intrinsic_reach_has_bad_weak_chord_scales_whose_every_neighboring_half_scale_is_good_on_the_same_filter
