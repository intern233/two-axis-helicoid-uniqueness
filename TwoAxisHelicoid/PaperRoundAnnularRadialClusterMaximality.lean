import TwoAxisHelicoid.PaperBaireAsymptoticallyRadialMaterialSampling
import Mathlib.Topology.Bases
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology TopologicalSpace
open scoped Topology

def roundIdealRadialPoint {r:ℝ}(w:RoundEndIdealCircle r)(t:ℝ):ℂ:=(t/r) • (w:ℂ)

theorem roundIdealRadialPoint_norm {r:ℝ}(rp:0<r)(w:RoundEndIdealCircle r){t:ℝ}(tp:0<t):
    ‖roundIdealRadialPoint w t‖=t:=by
  rw [roundIdealRadialPoint,norm_smul,Real.norm_of_nonneg (div_pos tp rp).le,w.property,div_mul_cancel₀ _ rp.ne']

theorem roundIdealRadialPoint_direction {r:ℝ}(rp:0<r)(base:RoundEndIdealCircle r){z:ℂ}(nz:z≠0):
    roundIdealRadialPoint (roundMaterialDirection rp base z) ‖z‖=z:=by
  classical
  have zz:‖z‖≠0:=norm_ne_zero_iff.mpr nz
  rw [roundIdealRadialPoint,show ((roundMaterialDirection rp base z):ℂ)=(r/‖z‖) • z by simp [roundMaterialDirection,nz],smul_smul]
  rw [show ‖z‖/r*(r/‖z‖)=1 by field_simp,one_smul]

/-- For a continuous observable on a finite round collar, actual straight
material radii recover the entire unrestricted cluster at every angle in
one dense G-delta set. No extension to the circle is assumed. -/
theorem round_annular_continuous_observable_has_full_exact_radial_cluster_at_residual_angles
    {E:Type*}[MetricSpace E][SecondCountableTopology E]{r R:ℝ}(rp:0<r)(rr:r<R)(base:RoundEndIdealCircle r)
    (f:ℂ→E)(ct:ContinuousOn f {z:ℂ|r<‖z‖ ∧ ‖z‖<R}):
    ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,∀y:E,
      MapClusterPt y (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) f ↔
        ∃t:ℕ→ℝ,(∀k,r<t k ∧ t k<R) ∧ Tendsto t atTop (𝓝 r) ∧
          Tendsto (fun k=>f (roundIdealRadialPoint w (t k))) atTop (𝓝 y):=by
  classical
  let _:CompleteSpace (RoundEndIdealCircle r):=(show IsClosed {z:ℂ|‖z‖=r} from isClosed_eq continuous_norm continuous_const).completeSpace_coe
  obtain ⟨U,baseU⟩:=TopologicalSpace.exists_seq_basis E
  let e(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have ep(n:ℕ):0<e n:=by dsimp [e];positivity
  have et:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let T(n:ℕ):Set ℝ:={t|r<t ∧ t<R ∧ t<r+e n}
  let O(i n:ℕ):Set (RoundEndIdealCircle r):=⋃t:T n,{w|f (roundIdealRadialPoint w t.val)∈U i}
  have op(i n:ℕ):IsOpen (O i n):=by
    apply isOpen_iUnion
    intro t
    let H:=fun w:RoundEndIdealCircle r=>roundIdealRadialPoint w t.val
    have hc:Continuous H:=by
      change Continuous (fun w:RoundEndIdealCircle r=>(t.val/r) • (w:ℂ))
      fun_prop
    have cont:Continuous (f ∘ H):=by
      apply continuous_iff_continuousAt.mpr
      intro w
      have pos:=rp.trans t.property.1
      have rz:‖H w‖=t.val:=roundIdealRadialPoint_norm rp w pos
      have valid:r<‖H w‖ ∧ ‖H w‖<R:=by rw [rz];exact ⟨t.property.1,t.property.2.1⟩
      have oA:IsOpen {z:ℂ|r<‖z‖ ∧ ‖z‖<R}:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      exact (ct.continuousAt (oA.mem_nhds valid)).comp hc.continuousAt
    exact (baseU.isOpen (mem_range_self i)).preimage cont
  let G:=⋂ij:ℕ×ℕ,O ij.1 ij.2 ∪ (closure (O ij.1 ij.2))ᶜ
  have opG(ij:ℕ×ℕ):IsOpen (O ij.1 ij.2 ∪ (closure (O ij.1 ij.2))ᶜ):=(op ..).union isClosed_closure.isOpen_compl
  have deG(ij:ℕ×ℕ):Dense (O ij.1 ij.2 ∪ (closure (O ij.1 ij.2))ᶜ):=by
    intro w
    by_cases inCl:w∈closure (O ij.1 ij.2)
    · exact closure_mono subset_union_left inCl
    · exact subset_closure (Or.inr inCl)
  refine ⟨G,IsGδ.iInter_of_isOpen opG,dense_iInter_of_isOpen opG deG,?_⟩
  intro w gw y
  constructor
  · intro cp
    obtain ⟨z,hz,approach⟩:=cp.exists_seq_tendsto
    have ang:=approach.mono_right nhdsWithin_le_nhds
    have deep:∀ᶠ k in atTop,r<‖z k‖:=approach.eventually self_mem_nhdsWithin
    have normL:Tendsto (fun k=>‖z k‖) atTop (𝓝 r):=by simpa only [w.property] using ang.norm
    have data(n:ℕ):∃t∈T n,dist (f (roundIdealRadialPoint w t)) y<e n:=by
      obtain ⟨_,⟨i,rfl⟩,yin,small⟩:=baseU.exists_subset_of_mem_open (mem_ball_self (ep n)) isOpen_ball
      have obs:=hz.eventually ((baseU.isOpen (mem_range_self i)).mem_nhds yin)
      have recur:w∈closure (O i n):=by
        rw [Metric.mem_closure_iff]
        intro δ dp
        have cutoff:r<min R (r+min (e n) (δ/2)):=lt_min rr (lt_add_of_pos_right _ (lt_min (ep _) (half_pos dp)))
        obtain ⟨k,hit,lower,thin,near⟩:=(obs.and (deep.and ((normL.eventually (gt_mem_nhds cutoff)).and (Metric.tendsto_nhds.mp ang (δ/2) (half_pos dp))))).exists
        have nn:z k≠0:=norm_pos_iff.mp (rp.trans lower)
        let v:=roundMaterialDirection rp base (z k)
        have ht:‖z k‖∈T n:=⟨lower,thin.trans_le (min_le_left _ _),(thin.trans_le (min_le_right _ _)).trans_le (add_le_add le_rfl (min_le_left _ _))⟩
        have vo:v∈O i n:=by
          refine mem_iUnion.mpr ⟨⟨‖z k‖,ht⟩,?_⟩
          change f (roundIdealRadialPoint v ‖z k‖)∈U i
          rw [roundIdealRadialPoint_direction rp base nn]
          exact hit
        refine ⟨v,vo,?_⟩
        change dist (w:ℂ) (v:ℂ)<δ
        have dd:=round_material_direction_realizes_distance rp base nn
        rw [abs_of_pos (sub_pos.mpr lower)] at dd
        have tri:=dist_triangle (w:ℂ) (z k) (v:ℂ)
        rw [dist_comm (w:ℂ) (z k)] at tri
        have r2:‖z k‖<r+δ/2:=(thin.trans_le (min_le_right _ _)).trans_le (add_le_add le_rfl (min_le_right _ _))
        change dist (z k) (v:ℂ)=‖z k‖-r at dd
        linarith
      have mark:w∈O i n:=(mem_iInter.mp gw (i,n)).resolve_right (not_not.mpr recur)
      obtain ⟨t,hit⟩:=mem_iUnion.mp mark
      exact ⟨t.val,t.property,small hit⟩
    choose t good obs using data
    have small:Tendsto (fun k=>dist (t k) r) atTop (𝓝 0):=by
      apply squeeze_zero (fun _=>dist_nonneg) _ et
      intro k
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (good k).1)]
      linarith [(good k).2.2]
    exact ⟨t,fun k=>⟨(good k).1,(good k).2.1⟩,tendsto_iff_dist_tendsto_zero.mpr small,
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _=>dist_nonneg) (fun k=>(obs k).le) et)⟩
  · rintro ⟨t,ht,near,cl⟩
    have rw0:roundIdealRadialPoint w r=(w:ℂ):=by rw [roundIdealRadialPoint,div_self rp.ne',one_smul]
    have cv:Continuous (roundIdealRadialPoint w):=(continuous_id.div_const r).smul continuous_const
    have al:=((cv.tendsto r).comp near)
    rw [rw0] at al
    apply MapClusterPt.of_comp (tendsto_nhdsWithin_iff.mpr ⟨al,Eventually.of_forall (fun k=>
      (show r<‖roundIdealRadialPoint w (t k)‖ by rw [roundIdealRadialPoint_norm rp w (rp.trans (ht k).1)];exact (ht k).1))⟩)
    exact cl.mapClusterPt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_annular_continuous_observable_has_full_exact_radial_cluster_at_residual_angles
