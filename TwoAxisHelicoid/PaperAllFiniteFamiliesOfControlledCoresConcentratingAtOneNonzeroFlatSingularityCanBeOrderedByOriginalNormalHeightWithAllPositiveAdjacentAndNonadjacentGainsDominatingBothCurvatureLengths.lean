import TwoAxisHelicoid.PaperAtTwoCoresConvergingToTheSameNonzeroTrueFlatLevelWhoseSpatialSeparationDominatesBothCurvatureLengthsTheActualSignedNormalHeightGapDominatesTheirPhysicalSeparation
import Mathlib.Data.Fin.Tuple.Sort
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- Every interior index is a single controlled core with both higher and
lower controlled neighbors. All original extrinsic and intrinsic
distances are retained under the height ordering. -/
def IsOrderedOriginalCurvatureCoreFamily (s:PaperSurface)(a A γ e K:ℝ)(p:s.carrier)(w n:E3){N:ℕ}(F:Fin N→s.carrier):Prop:=
  let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
  let κ:=surfaceCurvatureScale (fun q=>a • s.position q)
  let d:=fun x q:s.carrier=>a*(riemannianEDistOf s.physicalInducedMetric x q).toReal
  0<K ∧ 0<e ∧ (∀j:Fin N,d p (F j)≤K⁻¹ ∧ dist (X (F j)) w≤A*e ∧ K<e*κ (F j) ∧
    ∀v:s.carrier,HasShortPhysicalPath X (F j) v (K/κ (F j))→κ v≤2*κ (F j)) ∧
  ∀j k:Fin N,j<k→
    let t:=dist (X (F k)) (X (F j))
    let h:=inner ℝ (X (F k)-X (F j)) n
    K*e<d (F j) (F k) ∧ γ*t<h ∧ K≤t*κ (F j) ∧ K≤t*κ (F k) ∧ γ*K<h*κ (F j) ∧ γ*K<h*κ (F k)

theorem any_finite_family_of_mutually_separated_controlled_cores_at_a_nonzero_flat_singularity_admits_an_order_with_positive_true_height_gains_dominating_both_curvature_lengths:
    ∃γ>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}{A:ℝ}{e K:ℕ→ℝ}{p:ℕ→s.carrier}{N:ℕ}(F:ℕ→Fin N→s.carrier),
    w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    Tendsto e (D.l:Filter ℕ) (𝓝 0)→Tendsto K (D.l:Filter ℕ) atTop→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    (∀ᶠ i in (D.l:Filter ℕ),0<K i ∧ 0<e i ∧
      (∀j:Fin N,d i (p i) (F i j)≤(K i)⁻¹ ∧ dist (X i (F i j)) w≤A*e i ∧ K i<e i*κ i (F i j) ∧
        ∀v:s.carrier,HasShortPhysicalPath (X i) (F i j) v (K i/κ i (F i j))→κ i v≤2*κ i (F i j)) ∧
      ∀j k:Fin N,j≠k→K i*e i<d i (F i j) (F i k) ∧ K i≤dist (X i (F i k)) (X i (F i j))*κ i (F i j))→
    ∃G:ℕ→Fin N→s.carrier,∀ᶠ i in (D.l:Filter ℕ),IsOrderedOriginalCurvatureCoreFamily s (a i) A γ (e i) (K i) (p i) w n (G i) := by
  classical
  obtain ⟨γ,gp,angle⟩:=the_signed_normal_height_gap_between_two_cocentrating_original_cores_dominates_their_spatial_distance_if_that_distance_dominates_both_curvature_lengths
  refine ⟨γ,gp,?_⟩
  intro s core a D w n A e K p N F nz wh flat ν normal ez grows X κ d info
  have loc(j:Fin N):Tendsto (fun i=>X i (F i j)) (D.l:Filter ℕ) (𝓝 w):=by
    have lz:Tendsto (fun i=>A*e i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using ez.const_mul A
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [info,lz.eventually_lt_const ep] with i f upper
    exact ((f.2.2.1 j).2.1).trans_lt upper
  have high(j:Fin N):Tendsto (fun i=>κ i (F i j)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ grows
    filter_upwards [info,ez.eventually_lt_const zero_lt_one] with i f small
    have big:= (f.2.2.1 j).2.2.1
    have pos:0<κ i (F i j):=pos_of_mul_pos_right (f.1.trans big) f.2.1.le
    exact big.le.trans (mul_le_of_le_one_left pos.le small.le)
  have cap(j:Fin N)(B:ℝ)(_bp:0<B):∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (F i j) q (B/κ i (F i j))→κ i q≤2*κ i (F i j):=by
    filter_upwards [info,grows.eventually_ge_atTop B,(high j).eventually_gt_atTop 0] with i f ub pos
    exact fun q path=>(f.2.2.1 j).2.2.2 q (path.mono ((div_le_div_iff_of_pos_right pos).mpr ub))
  have both:∀ᶠ i in (D.l:Filter ℕ),∀j k:Fin N,j≠k→γ*dist (X i (F i k)) (X i (F i j)) < |inner ℝ (X i (F i k)-X i (F i j)) n|:=by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    by_cases ne:j=k
    · exact Filter.Eventually.of_forall (fun _ h=>False.elim (h ne))
    have h₀:=tendsto_atTop_mono' _ (info.mono fun _ f=>(f.2.2.2 j k ne).2) grows
    have h₁:=tendsto_atTop_mono' _ (info.mono fun _ f=>(f.2.2.2 k j (Ne.symm ne)).2) grows
    have direct:=angle D flat nz wh normal (fun i=>F i j) (fun i=>F i k) (loc j) (loc k) (high j) (cap j) h₀ (by simpa only [dist_comm] using h₁)
    exact direct.mono (fun _ h _=>h)
  let height:=fun (i:ℕ)(j:Fin N)=>inner ℝ (X i (F i j)) n
  let σ:=fun i=>Tuple.sort (height i)
  let G:=fun i (j:Fin N)=>F i (σ i j)
  refine ⟨G,?_⟩
  filter_upwards [info,both] with i f angles
  refine ⟨f.1,f.2.1,fun j=>f.2.2.1 (σ i j),?_⟩
  intro j k lt
  let u:=σ i j
  let v:=σ i k
  have ne:u≠v:=fun eq=>lt.ne ((σ i).injective eq)
  have asc:height i u≤height i v:=Tuple.monotone_sort (height i) lt.le
  have plus:0≤ inner ℝ (X i (F i v)-X i (F i u)) n:=by rw [inner_sub_left];exact sub_nonneg.mpr asc
  have first:=f.2.2.2 u v ne
  have second:=f.2.2.2 v u (Ne.symm ne)
  have diff:=angles u v ne
  rw [abs_of_nonneg plus] at diff
  have reverse:K i≤dist (X i (F i v)) (X i (F i u))*κ i (F i v):=by simpa only [dist_comm (X i (F i v))] using second.2
  have gain(l:Fin N)(base:K i≤dist (X i (F i v)) (X i (F i u))*κ i (F i l)):γ*K i< inner ℝ (X i (F i v)-X i (F i u)) n*κ i (F i l):=by
    have pos:0<κ i (F i l):=pos_of_mul_pos_right (f.1.trans ((f.2.2.1 l).2.2.1)) f.2.1.le
    nlinarith only [mul_le_mul_of_nonneg_left base gp.le,mul_lt_mul_of_pos_right diff pos]
  exact ⟨first.1,diff,first.2,reverse,gain _ first.2,gain _ reverse⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_finite_family_of_mutually_separated_controlled_cores_at_a_nonzero_flat_singularity_admits_an_order_with_positive_true_height_gains_dominating_both_curvature_lengths
