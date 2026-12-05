import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasOneControlledCoreInsideAnExpandingOriginalOneSidedBallWithEitherStrongUpwardSuccessorsOnTrueShortPathsOrExactUnitFirstCrossingsAboveAnEntireInfiniteRegularSlab
import TwoAxisHelicoid.PaperHigherExactPositiveFirstRadiiOfTheOriginalMaterialAreOrderedAndEitherAllPinchAtTheBaseUnitSingularCapOrAHigherRadiusOpensAUniformlyRegularPositiveAnnulusBeyondThatSphere
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The higher thresholds and the original cap test use the very same
base zoom, chosen plane, core, and filter as the regular slab. -/
theorem every_first_merger_has_upward_short_successors_or_a_first_crossing_regular_slab_with_a_positive_unit_cap_singularity_precisely_when_all_higher_exact_crossing_radii_pinch:
    ∃γ>0,∃η>0,∃P>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p q:ℕ→s.carrier)(S:ℕ→ℝ),
    let d:=fun i (v:s.carrier)=>dist (X i v) (X i (p i))
    let h:=fun i (v:s.carrier)=>inner ℝ (X i v-X i (p i)) n
    Tendsto S (D.l:Filter ℕ) atTop ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (S i/2)→S i<‖coordinateToEuclidean (s.position u)‖ ∧ inner ℝ (X i u) n<(S i)⁻¹) ∧
    Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>X i (q i)) (D.l:Filter ℕ) (𝓝 w) ∧
    Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
    (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,HasShortPhysicalPath (X i) (p i) v (K/κ i (p i))→κ i v≤2*κ i (p i)) ∧
    Tendsto (fun i=>d i (q i)*κ i (q i)) (D.l:Filter ℕ) atTop ∧ (∀ᶠ i in (D.l:Filter ℕ),0<h i (q i)) ∧ (
    (∀H>0,∀R>0,∃L>0,∃δ>0,∀ᶠ i in (D.l:Filter ℕ),∃u:s.carrier,
      HasShortPhysicalPath (X i) (p i) u (L/κ i (p i)) ∧ δ*κ i (p i)≤κ i u ∧ κ i u≤2*κ i (p i) ∧
      H/κ i (p i)<h i u ∧ R<(h i u-H/κ i (p i))*κ i u ∧
      ∀v:s.carrier,HasShortPhysicalPath (X i) u v (R/κ i u)→H/κ i (p i)< h i v ∧ κ i v≤2*κ i u) ∨
    ∃H₀>1,∃z:ℕ→ℕ→s.carrier,
    let r:=fun j i=>d i (z j i)
    let T:=r 0
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>(T i)⁻¹ • (X i u-o i)
    let S:=ActualSecondaryCurvatureConcentrations s a T o (D.l:Filter ℕ)
    Tendsto T (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>T i*κ i (p i)) (D.l:Filter ℕ) atTop ∧
    (∀j:ℕ,∀ᶠ i in (D.l:Filter ℕ),0<r j i ∧ γ*r j i<h i (z j i) ∧ r j i*κ i (z j i)=H₀+(j:ℝ) ∧
      ∀u:s.carrier,0≤h i u→d i u<r j i→d i u*κ i u<H₀+(j:ℝ)) ∧
    (0:E3)∈S ∧ (∀x:E3,0< inner ℝ x n→inner ℝ x n<η→x∉S) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∃β:Path (p i) (z 0 i),(∀u:unitInterval,‖Z i (β u)‖<P) ∧
      ∀h∈Icc (0:ℝ) γ,∃u:unitInterval,inner ℝ (Z i (β u)) n=h) ∧
    (∀j k:ℕ,j≤k→∀ᶠ i in (D.l:Filter ℕ),r j i≤r k i) ∧
    ((∀j:ℕ,Tendsto (fun i=>r j i/T i) (D.l:Filter ℕ) (𝓝 1)) ↔ ∃x∈S,‖x‖=1 ∧ γ≤ inner ℝ x n) ∧
    ((¬∃x∈S,‖x‖=1 ∧ γ≤ inner ℝ x n)→
      ∃j:ℕ,∃ε>0,(∀k≥j,∀ᶠ i in (D.l:Filter ℕ),1+ε≤r k i/T i) ∧
        ∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,0≤ inner ℝ (Z i u) n→1/2≤‖Z i u‖→‖Z i u‖<1+ε→T i*κ i u<2*(H₀+j))) := by
  classical
  obtain ⟨γ,gp,η,ep,P,pp,all⟩:=every_first_merger_has_a_core_inside_an_expanding_one_sided_ball_with_either_strong_accessible_upward_successors_or_exact_first_crossings_sweeping_a_whole_regular_horizontal_slab
  refine ⟨γ,gp,η,ep,P,pp,?_⟩
  intro s core a D m plane ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,q,S,sgrow,ceiling,pw,qw,pc,cap,qg,qh,either⟩:=all D plane normal
  refine ⟨n,sg,cn,w,ws,wh,wu,p,q,S,sgrow,ceiling,pw,qw,pc,cap,qg,qh,?_⟩
  rcases either with strong|⟨C,cp,allB⟩
  · exact Or.inl strong
  · right
    let d:=fun i (v:s.carrier)=>dist (X i v) (X i (p i))
    let h:=fun i (v:s.carrier)=>inner ℝ (X i v-X i (p i)) n
    let H₀:=C+2+γ⁻¹
    let H:=fun j:ℕ=>H₀+(j:ℝ)
    have large:1<H₀:=by dsimp only [H₀];linarith only [cp,inv_pos.mpr gp]
    have cs(j:ℕ):C≤C+(j:ℝ):=by linarith only [Nat.cast_nonneg (α:=ℝ) j]
    let allJ:=fun j:ℕ=>allB (C+(j:ℝ)) (cs j)
    choose z v unit vh near tiny big data origin strip compact using allJ
    let r:=fun j i=>d i (z j i)
    have facts(j:ℕ):∀ᶠ i in (D.l:Filter ℕ),0<r j i ∧ γ*r j i<h i (z j i) ∧ r j i*κ i (z j i)=H j ∧ ∀u:s.carrier,0≤h i u→d i u<r j i→d i u*κ i u<H j:=by
      have eq:C+(j:ℝ)+2+γ⁻¹=H j:=by dsimp only [H,H₀];ring
      filter_upwards [data j] with i f
      exact ⟨f.1,f.2.2.1,f.2.2.2.1.trans eq,fun u sgn early=>(f.2.2.2.2.1 u sgn early).trans_eq eq⟩
    have monotone:Monotone H:=fun _ _ le=>add_le_add_right (Nat.cast_le.mpr le) H₀
    have diverge:Tendsto H atTop atTop:=tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have positive(j:ℕ):0<H j:=by dsimp only [H];linarith only [large,Nat.cast_nonneg (α:=ℝ) j]
    have test:= the_higher_exact_positive_original_crossings_are_ordered_and_their_first_radii_all_pinch_exactly_at_a_true_unit_cap_singularity_or_leave_a_whole_uniformly_regular_annulus_beyond_one s D.l a p n gp z positive monotone diverge (fun j=>(facts j).mono (fun _ f=>⟨f.1,f.2.1.le,f.2.2.1.ge,f.2.2.2⟩))
    refine ⟨H₀,large,z,tiny 0,big 0,facts,origin 0,strip 0,?_,test⟩
    filter_upwards [data 0] with i f
    obtain ⟨_,_,V,_,_,_,β,inside,sweep⟩:=f.2.2.2.2.2
    exact ⟨β,fun u=>(inside u).2,sweep⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_upward_short_successors_or_a_first_crossing_regular_slab_with_a_positive_unit_cap_singularity_precisely_when_all_higher_exact_crossing_radii_pinch
