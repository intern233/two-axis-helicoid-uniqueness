import TwoAxisHelicoid.PaperEvenForARegularChoiceOfSecondaryOriginOneGenuineCurvatureConcentrationAnywhereForcesUniformShortCurvedSuccessorsInEveryDirectionOnEveryCompactWindowOfRegularHeights
import TwoAxisHelicoid.PaperAtAnExactUnitCurvatureMaterialOriginVanishingPositiveHeightCurvatureProductsOnOneFixedIntrinsicBallForceActualSecondaryCurvatureConcentrationAtTheOriginItself
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem under_a_vanishing_height_curvature_product_on_true_intrinsic_windows_every_positive_regular_height_is_omitted_by_each_finite_window_of_a_first_merger_zoom_with_a_true_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(p:ℕ→s.carrier){c e:ℕ→ℝ}(grow:Tendsto c (D.l:Filter ℕ) atTop)(ez:Tendsto e (D.l:Filter ℕ) (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→S.Nonempty→
    (∀M>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→inner ℝ (Z i u) n*((c i)⁻¹*κ i u)≤e i)→
    ∀H>0,(∀x∈S,inner ℝ x n≠H)→∀M>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,
      HasShortPhysicalPath (X i) (p i) u (M/c i)→inner ℝ (Z i u) n≠H := by
  intro X o Z κ S pw live law H hp clear M mp
  let t:=fun i=>if 0<c i then (c i)⁻¹ else 1
  let b:=fun i=>a i/t i
  let Y:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (p i) (b i)
  have tp(i:ℕ):0<t i:=by dsimp only [t];split <;> positivity
  have pos:=grow.eventually_gt_atTop 0
  have same:t=ᶠ[(D.l:Filter ℕ)] (fun i=>(c i)⁻¹):=pos.mono fun i ci=>by dsimp only [t];rw [ite_eq_left ci]
  have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=(tendsto_inv_atTop_zero.comp grow).congr' same.symm
  have sets:ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)=S:=by
    ext x
    constructor <;> intro xs r rp B
    · filter_upwards [xs r rp B,same] with i ⟨v,near,tall⟩ eq
      exact ⟨v,eq ▸ near,eq ▸ tall⟩
    · filter_upwards [xs r rp B,same] with i ⟨v,near,tall⟩ eq
      exact ⟨v,eq.symm ▸ near,eq.symm ▸ tall⟩
  let K:=closedBall (0:E3) M ∩ (fun y:E3=>inner ℝ y n) ⁻¹' {H}
  have compact:IsCompact K:=(isCompact_closedBall 0 M).inter_right (isClosed_singleton.preimage (continuous_id.inner continuous_const))
  have none(x:E3)(mem:x∈K):inner ℝ n x∉(fun z:E3=>inner ℝ n z) '' ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ):=by
    rintro ⟨z,zs,eq⟩
    change inner ℝ n z=inner ℝ n x at eq
    rw [real_inner_comm z n,real_inner_comm x n] at eq
    exact clear z (sets ▸ zs) (eq.trans mem.2)
  obtain ⟨δ,dp,success⟩:=one_genuine_concentration_anywhere_in_a_secondary_zoom_gives_uniform_curved_original_successors_with_strict_directional_gain_on_every_compact_window_of_regular_heights D nz wh flat normal p tp tz pw (sets ▸ live) K compact none M mp
  filter_upwards [success,law (2*M) (by positivity),same,pos,ez.eventually_lt_const (mul_pos hp dp)] with i gain cap eq ci small u path level
  have phys(v:s.carrier):Y i v=Z i v:=by
    dsimp only [Y,Z,b,X,o,comp_apply,centeredCurvatureDilation]
    rw [map_smul,map_sub,←smul_sub,smul_smul,eq,div_inv_eq_mul,mul_comm]
  have space(v z:s.carrier):dist (Y i v) (Y i z)=c i*dist (X i v) (X i z):=by
    rw [phys,phys];dsimp only [Z];rw [dist_smul₀,Real.norm_of_nonneg ci.le,dist_sub_right]
  have back(v z:s.carrier):dist (X i v) (X i z)=(c i)⁻¹*dist (Y i v) (Y i z):=by rw [space,←mul_assoc,inv_mul_cancel₀ ci.ne',one_mul]
  have orig:Y i (p i)=0:=by rw [phys];simp only [Z,o,sub_self,smul_zero]
  have inside:Y i u∈K:=by
    refine ⟨?_,?_⟩
    swap
    · change inner ℝ (Y i u) n=H
      rwa [phys]
    rw [mem_closedBall_zero_iff,←dist_zero_right,←orig,space,mul_comm]
    exact (le_div_iff₀ ci).mp path.dist_le
  obtain ⟨v,step,above,high⟩:=gain u inside n flat.1
  change HasShortPhysicalPath (Y i) u v M at step
  have next:HasShortPhysicalPath (X i) u v (M/c i):=by simpa only [div_eq_inv_mul] using step.of_dist_scale (inv_pos.mpr ci) back
  have joined:=path.trans_double next
  rw [←mul_div_assoc] at joined
  have limit:=cap v joined
  change δ≤ inner ℝ n (Y i v-Y i u) at above
  rw [phys,phys,inner_sub_right,real_inner_comm (Z i v) n,real_inner_comm (Z i u) n,level] at above
  have hv:H≤ inner ℝ (Z i v) n:=by linarith only [above,dp]
  have bp:0<b i:=div_pos (D.marks.positive i) (tp i)
  have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal bp 0 v
  have smallscale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 v
  simp only [sub_zero] at scale smallscale
  have kk:κ i v=surfaceCurvatureScale s.position v/a i:=smallscale
  change δ ≤ surfaceCurvatureScale (fun u=>b i • s.position u) v at high
  rw [scale] at high
  have iden:surfaceCurvatureScale s.position v/b i=(c i)⁻¹*κ i v:=by dsimp only [b];rw [eq,kk];field_simp
  rw [iden] at high
  exact small.not_ge ((mul_le_mul hv high dp.le (hp.le.trans hv)).trans limit)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.under_a_vanishing_height_curvature_product_on_true_intrinsic_windows_every_positive_regular_height_is_omitted_by_each_finite_window_of_a_first_merger_zoom_with_a_true_singularity
