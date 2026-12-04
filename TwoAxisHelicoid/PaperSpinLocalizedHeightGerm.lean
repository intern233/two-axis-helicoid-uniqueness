import TwoAxisHelicoid.PaperSpinRegularHeightTransport
import TwoAxisHelicoid.PaperSpinCompactSmoothCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y]

theorem spin_localized_height_germ {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) {K O:Set Y}
    (ck:IsCompact K) (op:IsOpen O) (inc:K⊆O) (reg:∀y∈K,spinSurfaceRegularAt f y) :
    ∃ (b:Y→ℝ) (W:Y × ℝ→Y × ℝ), ContMDiff Rplane 𝓘(ℝ) ∞ b ∧ (∀y,b y∈Icc 0 1) ∧
      (∀y∈K,b =ᶠ[𝓝 y] 1) ∧ (∀y∉O,b =ᶠ[𝓝 y] 0) ∧
      (∀y,W (y,0)=(y,0)) ∧ (∀p,(W p).2=p.2) ∧
      ∀y,∀ᶠ p in 𝓝 (y,(0:ℝ)),ContMDiffAt PI PI ∞ W p ∧ f (W p).1=f p.1+b p.1*p.2 := by
  classical
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace ℂ Y
  let R:={y:Y | spinSurfaceRegularAt f y}
  have ro:IsOpen R := by
    let F (_:ℝ) (y:Y):=f y
    have opR:=spin_surface_family_regular_open F (fun a p z hz=>by
      have cs:ContDiffAt ℝ ∞ (f ∘ (chartAt ℂ a).symm) z := (sf.contMDiffAt.comp z (smoothSurfaceChartInverse_at a hz)).contDiffAt
      exact ContDiffAt.comp (g:=f ∘ (chartAt ℂ a).symm) (f:=Prod.snd) (p,z) cs contDiffAt_snd)
    exact opR.preimage (continuous_const (y:=(0:ℝ)) |>.prodMk (continuous_id (X:=Y)))
  obtain ⟨L,lc,kin,lsub⟩:=exists_compact_between ck (op.inter ro) (fun y m=>⟨inc m,reg y m⟩)
  obtain ⟨T,δ,dp,tube,zero,move⟩:=spin_compact_regular_height_translation sf lc (fun y hy=>(lsub hy).2)
  obtain ⟨b,sb,bounds,one,off⟩:=spin_compact_smooth_cutoff ck isOpen_interior kin
  let t (p:Y×ℝ):=(p.1,b p.1*p.2)
  let W (p:Y×ℝ):=if p.1∈interior L then ((T (t p)).1,p.2) else p
  have base (y:Y):W (y,0)=(y,0) := by
    by_cases yl:y∈interior L
    · simp [W,t,yl,zero _ (interior_subset yl)]
    · simp [W,yl]
  refine ⟨b,W,sb,bounds,one,(fun y yo=>off y (fun m=>yo (lsub (interior_subset m)).1)),base,?_,?_⟩
  · intro p
    by_cases pl:p.1∈interior L <;> simp [W,pl]
  · intro y
    by_cases yl:y∈interior L
    · have ty:t (y,0)∈T.source := by simpa [t] using (tube (a:=(y,(0:ℝ))) ⟨interior_subset yl,neg_lt_zero.mpr dp,dp⟩).1
      have st:ContMDiff PI PI ∞ t := contMDiff_fst.prodMk ((sb.comp contMDiff_fst).mul contMDiff_snd)
      have eq : W =ᶠ[𝓝 (y,(0:ℝ))] (fun p=>((T (t p)).1,p.2)) := by
        filter_upwards [continuousAt_fst (isOpen_interior.mem_nhds yl)] with p hp
        change p.1∈interior L at hp
        simp [W,hp]
      filter_upwards [eq.eventually_nhds,st.continuous.continuousAt (T.open_source.mem_nhds ty)] with p e ts
      have sm := (T.contMDiffOn_toFun _ ts).contMDiffAt (T.open_source.mem_nhds ts)
      exact ⟨((sm.comp p st.contMDiffAt).fst.prodMk contMDiffAt_snd).congr_of_eventuallyEq e,
        (congrArg (fun q:Y×ℝ=>f q.1) e.self_of_nhds).trans (move (t p) ts).2⟩
    · have away:∀ᶠ p:Y×ℝ in 𝓝 (y,0),b p.1=0 := (continuousAt_fst (p:=(y,(0:ℝ)))).tendsto.eventually (p:=fun x:Y=>b x=0) (off y yl)
      have eq : W =ᶠ[𝓝 (y,(0:ℝ))] id := by
        filter_upwards [away] with p hp
        by_cases pl:p.1∈interior L
        · simp [W,t,hp,pl,zero _ (interior_subset pl)]
        · simp [W,pl]
      filter_upwards [eq.eventually_nhds,away] with p e h
      exact ⟨contMDiffAt_id.congr_of_eventuallyEq e,by rw [e.self_of_nhds,h,zero_mul,add_zero];rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_localized_height_germ
