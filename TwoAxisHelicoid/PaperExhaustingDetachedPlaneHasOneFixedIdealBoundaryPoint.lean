import TwoAxisHelicoid.PaperOneRealIdealLabelOnTheDetachedCentralBarrier
import TwoAxisHelicoid.PaperDetachedCentralDisksWithFixedLimitingNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- One actual sequence of expanding core-detached disks, based near the
singular origin, whose complete inner disks all approach a single fixed
ideal point of the finite round end. -/
structure ExhaustingDetachedPlaneWithIdealLabel {M:Type*}[TopologicalSpace M]
    (Y:ℕ→M→E3)(N:M→E3)(d:M→ℂ)(core:M)(n:E3)(r:ℝ) where
  index:ℕ→ℕ
  cofinal:Tendsto index atTop atTop
  radius:ℕ→ℝ
  radiusPositive:∀k,0<radius k
  expands:Tendsto radius atTop atTop
  error:ℕ→ℝ
  errorPositive:∀k,0<error k
  vanishes:Tendsto error atTop (𝓝 0)
  angle:ℂ
  ideal:‖angle‖=r
  disk:∀k,DetachedFlatMaterialDisk (Y (index k)) N core (radius k) (8*radius k) (error k)
  normal:∀k,‖N (disk k).p-n‖<error k ∨ ‖N (disk k).p+n‖<error k
  uniform:∀ε>0,∀ᶠ k in atTop,∀u∈closedBall (0:E3) (radius k),
    inner ℝ u (N (disk k).p)=0→dist (d ((disk k).chart u)) angle<ε

theorem select_exhausting_true_detached_plane_with_a_single_fixed_ideal_angle
    {M:Type*}[TopologicalSpace M](Y:ℕ→M→E3)(N:M→E3)(d:M→ℂ)(core:M)(n:E3){r:ℝ}
    (disks:∀A T ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∃D:DetachedFlatMaterialDisk (Y i) N core A T ε,
      ‖N D.p-n‖<ε ∨ ‖N D.p+n‖<ε)
    (tail:∀A δ:ℝ,0<A→0<δ→∀ᶠ i:ℕ in atTop,∀q:M,q∉connectedComponentIn ((Y i) ⁻¹' ball 0 A) core→
        r<‖d q‖ ∧ ‖d q‖<r+δ)
    (angles:∀A η:ℝ,0<A→0<η→∀ᶠ i:ℕ in atTop,∀T ε:ℝ,0<T→ε≤1/4→∀D:DetachedFlatMaterialDisk (Y i) N core A T ε,
      ∀u∈closedBall (0:E3) (T/4),inner ℝ u (N D.p)=0→
      ∀v∈closedBall (0:E3) (T/4),inner ℝ v (N D.p)=0→dist (d (D.chart u)) (d (D.chart v))<η):
    Nonempty (ExhaustingDetachedPlaneWithIdealLabel Y N d core n r):=by
  let t:=fun k:ℕ=>(k:ℝ)+1
  let δ:=fun k=>(1/4:ℝ)/t k
  have tp(k):0<t k:=by dsimp [t];positivity
  have tg:Tendsto t atTop atTop:=tendsto_atTop_mono (fun k=>show (k:ℝ)≤t k from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have dp(k):0<δ k:=div_pos (by norm_num) (tp k)
  have small(k):δ k≤1/4:=by
    apply (div_le_iff₀ (tp k)).mpr
    dsimp [t];nlinarith only [Nat.cast_nonneg (α:=ℝ) k]
  have dz:Tendsto δ atTop (𝓝 0):=by simpa only [δ,Function.comp_apply,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp tg).const_mul (1/4:ℝ)
  have row(k:ℕ):∃i:ℕ,k≤ i ∧ ∃D:DetachedFlatMaterialDisk (Y i) N core (t k) (8*t k) (δ k),
      (‖N D.p-n‖<δ k ∨ ‖N D.p+n‖<δ k) ∧ (r<‖d D.p‖ ∧ ‖d D.p‖<r+δ k) ∧
      ∀u∈closedBall (0:E3) (t k),inner ℝ u (N D.p)=0→dist (d (D.chart u)) (d D.p)<δ k:=by
    obtain ⟨i,large,⟨D,axis⟩,bd,angle⟩:=((eventually_ge_atTop k).and ((disks (t k) (8*t k) (δ k) (dp k)).and
      ((tail (t k) (δ k) (tp k) (dp k)).and (angles (t k) (δ k) (tp k) (dp k))))).exists
    have width:0<8*t k:=mul_pos (by norm_num) (tp k)
    have detached:= (D.graph 0 (mem_ball_self width) (inner_zero_left _)).1
    rw [D.root] at detached
    refine ⟨i,large,D,axis,bd D.p detached,?_⟩
    intro u hu ort
    have rad:t k≤8*t k/4:=by linarith only [(tp k).le]
    have incl:closedBall (0:E3) (t k)⊆closedBall 0 (8*t k/4):=closedBall_subset_closedBall rad
    have close:=angle _ _ width (small k) D u (incl hu) ort 0 (incl (mem_closedBall_self (tp k).le)) (inner_zero_left _)
    rwa [D.root] at close
  choose f large D norm htail bound using row
  have grow:Tendsto f atTop atTop:=tendsto_atTop_mono large tendsto_id
  let Z:=fun k=>d (D k).p
  have inside(k):Z k∈closedBall (0:ℂ) (r+1):=mem_closedBall_zero_iff.mpr (by change ‖d (D k).p‖≤r+1;linarith only [(htail k).2,small k])
  obtain ⟨u,_,g,inc,hit⟩:=(isCompact_closedBall (0:ℂ) (r+1)).tendsto_subseq inside
  have absolute:Tendsto (fun k=>‖Z k‖) atTop (𝓝 r):=by
    have top:Tendsto (fun k=>r+δ k) atTop (𝓝 r):=by simpa only [add_zero] using (tendsto_const_nhds (x:=r)).add dz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top (fun k=>(htail k).1.le) (fun k=>(htail k).2.le)
  have same:‖u‖=r:=tendsto_nhds_unique hit.norm (absolute.comp inc.tendsto_atTop)
  refine ⟨⟨f ∘ g,grow.comp inc.tendsto_atTop,t ∘ g,(fun k=>tp _),tg.comp inc.tendsto_atTop,δ ∘ g,(fun k=>dp _),
    dz.comp inc.tendsto_atTop,u,same,(fun k=>D (g k)),(fun k=>norm _),?_⟩⟩
  intro ε ep
  filter_upwards [(dz.comp inc.tendsto_atTop).eventually_lt_const (half_pos ep),Metric.tendsto_nhds.mp hit _ (half_pos ep)] with k small near z hz ort
  have close:=bound (g k) z hz ort
  change δ (g k)<ε/2 at small
  change dist (Z (g k)) u<ε/2 at near
  change dist (d ((D (g k)).chart z)) (Z (g k))<δ (g k) at close
  exact (dist_triangle _ (Z (g k)) _).trans_lt (by linarith only [close,near,small])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.select_exhausting_true_detached_plane_with_a_single_fixed_ideal_angle

