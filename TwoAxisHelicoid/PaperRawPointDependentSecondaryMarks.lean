import TwoAxisHelicoid.PaperRawOriginalExactHeightFiniteEnds
import TwoAxisHelicoid.PaperPhysicalAnnularDiagonalSelection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 800000

/-- At an isolated-origin blowdown of an arbitrary original surface with
a noncompactifiable end, every nonhorizontal leaf admits a global physical conormal such that
each selected limiting position determines its own eventual requirements; all are
realized on the very same original indices and at the second scale set by that position. -/
theorem raw_exact_height_secondary_marks_with_point_dependent_events
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3, ‖n‖=1 ∧ ∀ x∈L \ P,
      let E := {w:E3 | inner ℝ w n = inner ℝ x n} \ P
      A.leaf x ≠ E →
      ∀ xr : x∈L \ P,
        letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) P, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) P => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              (∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position)) ∧
              (∀ b∈closure (range v), b∉range v →
                ∀ (Good : ℕ→E3→ℕ→Prop), (∀ i z,∀ᶠ j in (l:Filter ℕ),Good i z j) →
                ∃ t:ℕ→D, ∃ k:ℕ→ℕ, StrictMono k ∧ ∃ q:ℕ→s.carrier,
                  let Z := fun i => (t i).val.val.position
                  let X := fun i => coordinateToEuclidean (s.position (q i))
                  let β := fun i => a (k i)/‖Z i‖
                  (∀ i,Good i (Z i) (k i) ∧ (i:ℝ)+1<‖Z i‖ ∧ inner ℝ (a (k i) • X i) n=c) ∧
                  Tendsto (fun i=>v (t i)) atTop (𝓝 b) ∧ Tendsto (fun i=>‖Z i‖) atTop atTop ∧
                  Tendsto (fun i=>dist (a (k i) • X i) (Z i)) atTop (𝓝 0) ∧
                  (∀i,0<β i) ∧ Tendsto β atTop (𝓝 0) ∧
                  Tendsto (fun i=>dist (β i • X i) ((‖Z i‖)⁻¹ • Z i)) atTop (𝓝 0) ∧
                  Tendsto (fun i=>inner ℝ (β i • X i) n) atTop (𝓝 0) ∧
                  Tendsto (fun i=>(1+‖a (k i) • X i‖)*‖coordinateToEuclidean
                    (surfaceCartesianEquiv (N (X i)) ⨯₃ surfaceCartesianEquiv n)‖) atTop (𝓝 0)) := by
  obtain ⟨n,unit,all⟩ := raw_finite_conjugate_end_yields_exact_height_small_tilt_on_original s hs normal hS no finer shrinks A iso regular hits outside
  refine ⟨n,unit,?_⟩
  intro x xr E np pr
  let _ := (A.removableLeafChartCore finer regular pr).toTopologicalSpace
  obtain ⟨h,B,count,lines⟩ := all x xr np pr
  refine ⟨h,B,count,?_⟩
  intro c cb p D v
  obtain ⟨ve,cv,t,ends⟩ := lines c cb p
  refine ⟨ve,cv,t,?_⟩
  intro b bc miss Good events
  let e := fun i:ℕ => 1/((i:ℝ)+1)
  have ep (i:ℕ) : 0<e i := by dsimp [e]; positivity
  choose t vc high actual using fun i:ℕ => ends b bc miss ((i:ℝ)+1) (e i) (e i) (ep i) (ep i)
  let Z := fun i:ℕ => (t i).val.val.position
  let X := fun w:s.carrier => coordinateToEuclidean (s.position w)
  let g := fun w:s.carrier => ‖coordinateToEuclidean (surfaceCartesianEquiv (N (X w)) ⨯₃ surfaceCartesianEquiv n)‖
  let P := fun (i j:ℕ) (w:s.carrier) => dist (a j • X w) (Z i)<e i ∧ inner ℝ (a j • X w) n=c ∧ (1+‖a j • X w‖)*g w<e i
  have select (i:ℕ) : ∀ᶠ j in (l:Filter ℕ), ∃ w,P i j w := by
    filter_upwards [actual i (e i) (ep i)] with j ⟨w,loc,eq,_,tilt⟩
    exact ⟨w,loc,eq,tilt⟩
  obtain ⟨k,inc,q,row⟩ := choose_increasing_original_sample finer P select (fun i j => Good i (Z i) j) (fun i => events i (Z i))
  let r := fun i=>‖Z i‖
  let β := fun i=>a (k i)/r i
  have one (i:ℕ) : 1≤r i := by have h : (i:ℝ)+1<r i := high i; linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have rp (i:ℕ) : 0<r i := zero_lt_one.trans_le (one i)
  have top : Tendsto r atTop atTop := tendsto_atTop_mono (f:=fun i:ℕ => (i:ℝ)) (fun i => by
    have h : (i:ℝ)+1<r i := high i
    linarith only [h]) tendsto_natCast_atTop_atTop
  have tl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cv : Tendsto (fun i=>v (t i)) atTop (𝓝 b) := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
   (fun _=>dist_nonneg) (fun i=>le_of_lt (vc i)) tl)
  have close : Tendsto (fun i=>dist (a (k i) • X (q i)) (Z i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (row i).2.1.le) tl
  have bp (i:ℕ) : 0<β i := div_pos (A.positive _) (rp i)
  have small : Tendsto β atTop (𝓝 0) := squeeze_zero (fun i=>(bp i).le)
    (fun i=>div_le_self (A.positive _).le (one i)) (shrinks.comp inc.tendsto_atTop)
  have βeq (i:ℕ) : β i • X (q i)=(r i)⁻¹ • (a (k i) • X (q i)) := by simp only [β,div_eq_inv_mul,smul_smul]
  have normE (i:ℕ) : dist (β i • X (q i)) ((r i)⁻¹ • Z i) = (r i)⁻¹ * dist (a (k i) • X (q i)) (Z i) := by
    rw [βeq,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rp i))]
  have paired : Tendsto (fun i=>dist (β i • X (q i)) ((r i)⁻¹ • Z i)) atTop (𝓝 0) := by
    simp_rw [normE]
    simpa only [Function.comp_apply,zero_mul] using (tendsto_inv_atTop_zero.comp top).mul close
  have height (i:ℕ) : inner ℝ (β i • X (q i)) n=(r i)⁻¹*c := by rw [βeq,real_inner_smul_left,(row i).2.2.1]
  have ht : Tendsto (fun i=>inner ℝ (β i • X (q i)) n) atTop (𝓝 0) := by
    simp_rw [height]
    simpa only [Function.comp_apply,zero_mul] using ((tendsto_inv_atTop_zero.comp top).mul_const c)
  have tilt : Tendsto (fun i=>(1+‖a (k i) • X (q i)‖)*g (q i)) atTop (𝓝 0) := squeeze_zero
    (fun i => mul_nonneg (by positivity) (norm_nonneg _)) (fun i=>(row i).2.2.2.le) tl
  exact ⟨t,k,inc,q,fun i=>⟨(row i).1,high i,(row i).2.2.1⟩,cv,top,close,bp,small,paired,ht,tilt⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_exact_height_secondary_marks_with_point_dependent_events
