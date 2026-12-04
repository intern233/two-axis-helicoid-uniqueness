import TwoAxisHelicoid.PaperSpinSmoothChartGluing
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
local notation "TI" => 𝓘(ℝ,ℂ × ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_height_transverse_slice_local {H : Y × ℝ→Y × ℝ}
    (base : ∀ y,H (y,0)=(y,0)) {y:Y} (sm : ∀ᶠ w in 𝓝 (y,(0:ℝ)),ContMDiffAt PI PI ∞ H w)
    {d:ℝ} (height : HasDerivAt (fun t:ℝ=>(H (y,t)).2) d 0) (nd:d≠0) :
    IsLocalDiffeomorphAt PI PI ∞ H (y,0) := by
  let c:=chartAt ℂ y
  let C:=c.prod (OpenPartialHomeomorph.refl ℝ)
  let z:ℂ × ℝ:=(c y,0)
  have xs : (y,(0:ℝ))∈C.source := ⟨mem_chart_source ℂ y,mem_univ _⟩
  have zt : z∈C.target := C.map_source xs
  have Cfor (p:Y × ℝ) (hp:p∈C.source) : ContMDiffAt PI TI ∞ C p := by
    apply (contMDiffAt_prod_module_iff _).mpr
    exact ⟨(smoothSurfaceChart_at y hp.1).comp p contMDiffAt_fst,contMDiffAt_snd⟩
  have Cback (p:ℂ × ℝ) (hp:p∈C.target) : ContMDiffAt TI PI ∞ C.symm p :=
    ((smoothSurfaceChartInverse_at y hp.1).comp p contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
  have Cz : C (y,0)=z := rfl
  have Cz' : C.symm z=(y,0) := C.left_inv xs
  let P:=C ∘ H ∘ C.symm
  have Pz : P z=z := by dsimp only [P,Function.comp_apply];rw [Cz',base,Cz]
  have backT : Tendsto C.symm (𝓝 z) (𝓝 (y,0)) := Cz' ▸ C.symm.continuousAt zt
  have Ht : Tendsto H (𝓝 (y,0)) (𝓝 (y,0)) := by simpa only [base y] using sm.self_of_nhds.continuousAt.tendsto
  have sP : ∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ P w := by
    filter_upwards [C.open_target.mem_nhds zt,backT.eventually sm,(Ht.comp backT).eventually (C.open_source.mem_nhds xs)] with w wt s cs
    exact ((Cfor _ cs).comp w (s.comp w (Cback w wt))).contDiffAt
  have ground : ∀ᶠ x in 𝓝 (c y),P (x,0)=(x,0) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ y))] with x xt
    change (c ((H (c.symm x,0)).1),(H (c.symm x,0)).2)=(x,0)
    rw [base,c.right_inv xt]
  have vertical : HasDerivAt (fun t:ℝ=>(P (c y,t)).2) d 0 := by
    change HasDerivAt (fun t:ℝ=>(H (c.symm (c y),t)).2) d 0
    rwa [c.left_inv (mem_chart_source ℂ y)]
  obtain ⟨A,da⟩ := spin_product_transverse_derivative sP.self_of_nhds ground vertical nd
  let e:=sP.self_of_nhds.toOpenPartialHomeomorph P da (by simp)
  have es : z∈e.source := sP.self_of_nhds.mem_toOpenPartialHomeomorph_source da (by simp)
  have ep : e z=z := Pz
  have sb := spin_smooth_inverse_chart_neighborhood e es sP da
  have locP : IsLocalDiffeomorphAt TI TI ∞ P z :=
    spin_diffeomorph_of_chart_neighborhood e es EventuallyEq.rfl (sP.mono (fun _ s=>s.contMDiffAt)) (sb.mono (fun _ s=>s.contMDiffAt))
  have fNear : ∀ᶠ p in 𝓝 (y,(0:ℝ)),ContMDiffAt PI TI ∞ C p := Filter.Eventually.mono (C.open_source.mem_nhds xs) Cfor
  have bNear : ∀ᶠ p in 𝓝 z,ContMDiffAt TI PI ∞ C.symm p := Filter.Eventually.mono (C.open_target.mem_nhds zt) Cback
  have cLocal : IsLocalDiffeomorphAt PI TI ∞ C (y,0) := spin_diffeomorph_of_chart_neighborhood C xs EventuallyEq.rfl fNear bNear
  have ciLocal : IsLocalDiffeomorphAt TI PI ∞ C.symm z :=
    spin_diffeomorph_of_chart_neighborhood C.symm zt EventuallyEq.rfl bNear (by rw [Cz'];exact fNear)
  have comp := IsLocalDiffeomorphAt.comp TI (ℂ × ℝ) cLocal locP
  obtain ⟨q,qs,agree⟩ := IsLocalDiffeomorphAt.comp PI (Y × ℝ) comp (show IsLocalDiffeomorphAt TI PI ∞ C.symm ((P ∘ C) (y,0)) by change IsLocalDiffeomorphAt TI PI ∞ C.symm (P z);rwa [Pz])
  have germ : H =ᶠ[𝓝 (y,0)] q := by
    filter_upwards [C.open_source.mem_nhds xs,Ht.eventually (C.open_source.mem_nhds xs),q.open_source.mem_nhds qs] with w ws hs qw
    have v := agree qw
    change C.symm (C (H (C.symm (C w))))=q w at v
    rwa [C.left_inv ws,C.left_inv hs] at v
  exact spin_diffeomorph_of_chart_neighborhood q.toOpenPartialHomeomorph qs germ
    (Filter.Eventually.mono (q.open_source.mem_nhds qs) (fun w hw=>(q.contMDiffOn_toFun w hw).contMDiffAt (q.open_source.mem_nhds hw)))
    (Filter.Eventually.mono (q.open_target.mem_nhds (q.map_source qs)) (fun v hv=>(q.contMDiffOn_invFun v hv).contMDiffAt (q.open_target.mem_nhds hv)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_height_transverse_slice_local
