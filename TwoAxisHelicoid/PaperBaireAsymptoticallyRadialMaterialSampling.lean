import TwoAxisHelicoid.PaperRadialMaterialLabelInActualCollar
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Countably many observations that recur near every ideal angle recur
simultaneously at a dense G-delta set of individual angles by approaches
whose angular error is little-oh of their true radial distance to the boundary. -/
theorem residual_ideal_angles_recover_each_locally_recurring_countable_material_test
    {T ι:Type*}[Countable ι]{r:ℝ}(rp:0<r)(base:RoundEndIdealCircle r)(D:T→ℂ)(B:T→ℝ)(P:ι→T→Prop):
    ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,∀i:ι,
      (∃q:ℕ→T,(∀ᶠ k in atTop,P i (q k) ∧ r<‖D (q k)‖) ∧ Tendsto (D ∘ q) atTop (𝓝 (w:ℂ)) ∧ Tendsto (B ∘ q) atTop atTop) → ∃q:ℕ→T,
      (∀k,P i (q k) ∧ r<‖D (q k)‖) ∧ Tendsto (B ∘ q) atTop atTop ∧
      Tendsto (D ∘ q) atTop (𝓝 (w:ℂ)) ∧
      Tendsto (fun k=>dist (roundMaterialDirection rp base (D (q k))) w/(‖D (q k)‖-r)) atTop (𝓝 0):=by
  classical
  let _:CompleteSpace (RoundEndIdealCircle r):=(show IsClosed {z:ℂ|‖z‖=r} from isClosed_eq continuous_norm continuous_const).completeSpace_coe
  let L:=fun p:T=>roundMaterialDirection rp base (D p)
  let e(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have ep(k:ℕ):0<e k:=by dsimp [e];positivity
  have e1(k:ℕ):e k≤1:=by dsimp [e];apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have et:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let Q(i:ι)(k:ℕ):Set T:={p|P i p ∧ (k:ℝ)≤B p ∧ r<‖D p‖ ∧ ‖D p‖<r+e k}
  let O(i:ι)(k:ℕ):Set (RoundEndIdealCircle r):=⋃p:Q i k,ball (L p.val) ((‖D p.val‖-r)*e k)
  have op(i:ι)(k:ℕ):IsOpen (O i k):=isOpen_iUnion (fun _=>isOpen_ball)
  have recur(i:ι)(k:ℕ)(w:RoundEndIdealCircle r)
      (rich:∃q:ℕ→T,(∀ᶠ k in atTop,P i (q k) ∧ r<‖D (q k)‖) ∧ Tendsto (D ∘ q) atTop (𝓝 (w:ℂ)) ∧ Tendsto (B ∘ q) atTop atTop):
      w∈closure (O i k):=by
    rw [Metric.mem_closure_iff]
    intro δ hp
    obtain ⟨q,good,ang,far⟩:=rich
    have normL:Tendsto (fun n=>‖D (q n)‖) atTop (𝓝 r):=by simpa only [w.property,Function.comp_apply] using ang.norm
    have deep:=normL.eventually (gt_mem_nhds (show r<r+min (e k) (δ/2) from lt_add_of_pos_right _ (lt_min (ep _) (half_pos hp))))
    obtain ⟨n,⟨pass,above⟩,nf,thin,near⟩:=(good.and ((far.eventually_ge_atTop (k:ℝ)).and (deep.and (Metric.tendsto_nhds.mp ang (δ/2) (half_pos hp))))).exists
    have y: q n∈Q i k:=⟨pass,nf,above,thin.trans_le (add_le_add le_rfl (min_le_left _ _))⟩
    have hit:L (q n)∈O i k:=mem_iUnion.mpr ⟨⟨q n,y⟩,mem_ball_self (mul_pos (sub_pos.mpr above) (ep k))⟩
    refine ⟨L (q n),hit,?_⟩
    have dist0:=round_material_direction_realizes_distance rp base (norm_pos_iff.mp (rp.trans above))
    rw [abs_of_pos (sub_pos.mpr above)] at dist0
    have tri:=dist_triangle (w:ℂ) (D (q n)) ((L (q n)):ℂ)
    change dist (w:ℂ) (L (q n):ℂ)<δ
    have r2:‖D (q n)‖<r+δ/2:=thin.trans_le (add_le_add le_rfl (min_le_right _ _))
    change dist (D (q n)) (w:ℂ)<δ/2 at near
    rw [dist_comm (w:ℂ) (D (q n))] at tri
    change dist (D (q n)) (L (q n):ℂ)=‖D (q n)‖-r at dist0
    linarith
  let G:=⋂p:ι×ℕ,O p.1 p.2 ∪ (closure (O p.1 p.2))ᶜ
  have opG(p:ι×ℕ):IsOpen (O p.1 p.2 ∪ (closure (O p.1 p.2))ᶜ):=(op ..).union isClosed_closure.isOpen_compl
  have deG(p:ι×ℕ):Dense (O p.1 p.2 ∪ (closure (O p.1 p.2))ᶜ):=by
    intro w
    by_cases hc:w∈closure (O p.1 p.2)
    · exact closure_mono subset_union_left hc
    · exact subset_closure (Or.inr hc)
  refine ⟨G,IsGδ.iInter_of_isOpen opG,dense_iInter_of_isOpen opG deG,?_⟩
  intro w hw i rich
  have rows(k:ℕ):∃q∈Q i k,dist (L q) w<(‖D q‖-r)*e k:=by
    obtain ⟨p,inside⟩:=mem_iUnion.mp (show w∈O i k from (mem_iInter.mp hw (i,k)).resolve_right (not_not.mpr (recur i k w rich)))
    exact ⟨p.val,p.property,by rw [dist_comm (L p.val) w];exact mem_ball.mp inside⟩
  choose q data near using rows
  have above(k:ℕ):0<‖D (q k)‖-r:=sub_pos.mpr (data k).2.2.1
  have thin(k:ℕ):‖D (q k)‖-r<e k:=by linarith [(data k).2.2.2]
  have ratio(k:ℕ):dist (L (q k)) w/(‖D (q k)‖-r)<e k:=(div_lt_iff₀ (above k)).mpr
    ((near k).trans_eq (mul_comm _ _))
  refine ⟨q,fun k=>⟨(data k).1,(data k).2.2.1⟩,tendsto_atTop_mono (fun k=>(data k).2.1) tendsto_natCast_atTop_atTop,?_,
    squeeze_zero (fun k=>div_nonneg dist_nonneg (above k).le) (fun k=>(ratio k).le) et⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have bound(k:ℕ):dist (D (q k)) (w:ℂ)≤2*e k:=by
    have a:=round_material_direction_realizes_distance rp base (norm_pos_iff.mp (rp.trans (data k).2.2.1))
    rw [abs_of_pos (above k)] at a
    have tri:=dist_triangle (D (q k)) (L (q k):ℂ) (w:ℂ)
    have b:=near k
    change dist (L (q k):ℂ) (w:ℂ)<_ at b
    have c:=mul_le_of_le_one_right (above k).le (e1 k)
    change dist (D (q k)) (L (q k):ℂ)=‖D (q k)‖-r at a
    linarith [thin k]
  exact squeeze_zero (fun _=>dist_nonneg) bound (by simpa only [mul_zero] using et.const_mul (2:ℝ))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.residual_ideal_angles_recover_each_locally_recurring_countable_material_test
