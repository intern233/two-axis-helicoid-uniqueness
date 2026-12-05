import TwoAxisHelicoid.PaperEveryFirstMergerHasActualUpperHeightVariationalMaximizersAtItsSpatialContactBearingMacroscopicInterleavingSpiralsAndSuppressingPositiveHeightCurvatureProductsOnAllFiniteTrueIntrinsicWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The equatorial bound and the upper variational inequality impose
one distance-curvature threshold on every positive intrinsic window.
A failure of this threshold in any fixed spatial window is carried
by actual points escaping every finite intrinsic window of the core. -/
theorem the_true_positive_reciprocal_curvature_test_holds_on_every_short_path_window_at_an_upper_height_variational_spiral_core_and_spatial_failures_escape_all_such_windows
    (s:PaperSurface){l:Ultrafilter ℕ}{a:ℕ→ℝ}(p:ℕ→s.carrier)(n:E3){A γ J r:ℝ}(Ap:0<A)(gp:0<γ)(jp:0<J)(rp:0<r):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let d:=fun i (u:s.carrier)=>dist (X i u) (X i (p i))
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-X i (p i)) n
    let c:=fun i=>κ i (p i)
    Tendsto c (l:Filter ℕ) atTop→
    (∀K>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (K/c i)→0≤h i u→κ i u≤2*c i ∧ h i u*κ i u≤A)→
    (∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,J≤d i u*c i→d i u<r→|h i u|≤γ*d i u→γ*d i u*κ i u<1)→
    ∃C>0,(∀K>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (K/c i)→0≤h i u→d i u*κ i u≤C) ∧
      ((∀K>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,0≤h i u→d i u*c i≤K→d i u*κ i u≤C) ∨
        ∃K>0,∃q:ℕ→s.carrier,(∀ᶠ i in (l:Filter ℕ),0≤h i (q i) ∧ d i (q i)*c i≤K ∧ C<d i (q i)*κ i (q i)) ∧
          ∀M>0,∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) := by
  classical
  intro X κ d h c grow intrinsic cone
  let C:=2*J+(1+A)/γ
  have positive:0<C:=by dsimp only [C];positivity
  have fixed(K:ℝ)(kp:0<K):∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (K/c i)→0≤h i u→d i u*κ i u≤C:=by
    have small:Tendsto (fun i=>K/c i) (l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop grow
    filter_upwards [intrinsic K kp,cone,small.eventually_lt_const rp] with i arr directions tiny u path above
    have lt:d i u<r:=path.dist_le.trans_lt tiny
    obtain ⟨cur,product⟩:=arr u path above
    have denom:0<(1+A)/γ:=by positivity
    by_cases inside:d i u*c i<J
    · dsimp only [C]
      nlinarith only [inside,mul_le_mul_of_nonneg_left cur (show 0≤d i u from dist_nonneg),denom]
    have cap:γ*(d i u*κ i u)≤1+A:=by
      by_cases flat:h i u≤γ*d i u
      · have upper:=directions u (le_of_not_gt inside) lt (by rw [abs_of_nonneg above];exact flat)
        nlinarith only [upper,Ap]
      · nlinarith only [product,mul_le_mul_of_nonneg_right (le_of_not_ge flat) (surfaceCurvatureScale_nonnegative (fun v=>a i • s.position v) u)]
    have le:d i u*κ i u≤(1+A)/γ:=(le_div_iff₀ gp).mpr (by simpa only [mul_comm γ] using cap)
    dsimp only [C];linarith only [le,jp]
  refine ⟨C,positive,fixed,?_⟩
  by_cases all:∀K>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,0≤h i u→d i u*c i≤K→d i u*κ i u≤C
  · exact Or.inl all
  · right
    push Not at all
    obtain ⟨K,kp,marks⟩:=all
    let q:=fun i=>if yes:∃u:s.carrier,0≤h i u ∧ d i u*c i≤K ∧ C<d i u*κ i u then yes.choose else p i
    have event:∀ᶠ i in (l:Filter ℕ),0≤h i (q i) ∧ d i (q i)*c i≤K ∧ C<d i (q i)*κ i (q i):=marks.mono fun i yes=>by dsimp only [q];split <;> rename_i eq;exact eq.choose_spec;exact False.elim (eq yes)
    refine ⟨K,kp,q,event,?_⟩
    intro M mp
    filter_upwards [event,fixed M mp] with i bad cap path
    exact bad.2.2.not_ge (cap (q i) path bad.1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_positive_reciprocal_curvature_test_holds_on_every_short_path_window_at_an_upper_height_variational_spiral_core_and_spatial_failures_escape_all_such_windows
