import Mathlib.Analysis.Complex.Basic
import TwoAxisHelicoid.Vendor.Plateau.Topology.Covering.PathLiftingCriterion
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology ContDiff Manifold

/-- A single prescribed physical sheet at the center of a parameter disk
extends continuously over the entire disk if its lifts of the radial
segments continue. The chosen lifts need not vary continuously as data. -/
theorem matched_disk_section_of_radial_lifts {E:Type*} [TopologicalSpace E] [T2Space E]
    {F:E→ℂ} (localF:IsLocalHomeomorph F) {r:ℝ} (rp:0<r) {p:E} (origin:F p=0)
    (lifts:∀ z∈ball (0:ℂ) r,∃ γ:ℝ→E,ContinuousOn γ (Icc 0 1) ∧ γ 0=p ∧
      ∀ t∈Icc (0:ℝ) 1,F (γ t)=t • z) :
    ∃ G:ℂ→E,ContinuousOn G (ball (0:ℂ) r) ∧ G 0=p ∧ ∀ z∈ball (0:ℂ) r,F (G z)=z := by
  classical
  let U:=ball (0:ℂ) r
  have h (z:U) := lifts z z.property
  choose η cont start proj using h
  let β:=fun z:ℂ×ℝ=>if h:z.1∈U then η ⟨z.1,h⟩ z.2 else p
  have cp (z:ℂ) (hz:z∈U):ContinuousOn (fun t=>β (z,t)) (Icc 0 1):=by simpa [β,hz] using cont ⟨z,hz⟩
  have initial (z:ℂ) (hz:z∈U):β (z,0)=p:=by simpa [β,hz] using start ⟨z,hz⟩
  have base (z:ℂ) (hz:z∈U) (t:ℝ) (ht:t∈Icc 0 1):F (β (z,t))=t • z:=by simpa [β,hz] using proj ⟨z,hz⟩ t ht
  have family:ContinuousOn β (U ×ˢ Icc 0 1):=DifferentialGeometry.continuousOn_lift_family
    localF isOpen_ball (G:=fun q:ℂ×ℝ=>q.2 • q.1) (continuous_snd.smul continuous_fst).continuousOn cp initial base
  let G:=fun z:ℂ=>β (z,1)
  have zU:(0:ℂ)∈U:=mem_ball_self rp
  have zI:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have oI:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have same:= (T2Space.isSeparatedMap F).eqOn_of_comp_eqOn localF.isLocallyInjective isPreconnected_Icc
    (cp 0 zU) (continuousOn_const (c:=p))
    (fun t ht=>show F (β (0,t))=F p from (base 0 zU t ht).trans (by rw [smul_zero,origin])) zI (initial 0 zU)
  exact ⟨G,family.comp (continuousOn_id.prodMk continuousOn_const) (fun z hz=>⟨hz,oI⟩),
    same oI,fun z hz=>(base z hz 1 oI).trans (one_smul ℝ z)⟩

/-- Two sheets selected at a central fiber stay distinct and preserve
their transverse ordering on the whole connected disk. -/
theorem radially_lifted_sheets_keep_order {E:Type*} [TopologicalSpace E] [T2Space E]
    {F:E→ℂ} (localF:IsLocalHomeomorph F) (height:E→ℝ) (ch:Continuous height)
    (inj:Function.Injective (fun p:E=>(F p,height p))) {r:ℝ} (rp:0<r) {p q:E}
    (p₀:F p=0) (q₀:F q=0) (order:height p<height q)
    (lifts:∀ e∈({p,q}:Set E),∀ z∈ball (0:ℂ) r,∃ γ:ℝ→E,ContinuousOn γ (Icc 0 1) ∧ γ 0=e ∧
      ∀ t∈Icc (0:ℝ) 1,F (γ t)=t • z) :
    ∃ G H:ℂ→E,ContinuousOn G (ball (0:ℂ) r) ∧ ContinuousOn H (ball (0:ℂ) r) ∧
      G 0=p ∧ H 0=q ∧ ∀ z∈ball (0:ℂ) r,F (G z)=z ∧ F (H z)=z ∧ height (G z)<height (H z) := by
  obtain ⟨G,cG,baseG,gG⟩:=matched_disk_section_of_radial_lifts localF rp p₀ (lifts p (by simp))
  obtain ⟨H,cH,baseH,gH⟩:=matched_disk_section_of_radial_lifts localF rp q₀ (lifts q (by simp))
  have conn: IsPreconnected (ball (0:ℂ) r):=(convex_ball (0:ℂ) r).isPreconnected
  have origin: (0:ℂ)∈ball (0:ℂ) r:=mem_ball_self rp
  have neq (z:ℂ) (hz:z∈ball (0:ℂ) r):height (H z)-height (G z)≠0:=by
    intro same
    have meet: H z=G z:=inj (Prod.ext ((gH z hz).trans (gG z hz).symm) (sub_eq_zero.mp same))
    have eq:= (T2Space.isSeparatedMap F).eqOn_of_comp_eqOn localF.isLocallyInjective conn cH cG
      (fun x hx=>(gH x hx).trans (gG x hx).symm) hz meet origin
    rw [baseH,baseG] at eq
    exact order.ne (congrArg height eq).symm
  have gt:0<height (H 0)-height (G 0):=by rw [baseH,baseG];exact sub_pos.mpr order
  refine ⟨G,H,cG,cH,baseG,baseH,fun z hz=>⟨gG z hz,gH z hz,sub_pos.mp ?_⟩⟩
  exact conn.lt_of_ne ((ch.comp_continuousOn cH).sub (ch.comp_continuousOn cG)) neq ⟨0,origin,gt⟩ hz

end TwoAxisHelicoid.Paper
