import TwoAxisHelicoid.PaperSpinCompactSurfaceQuadratic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology TopologicalSpace Bundle CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

open Filter
theorem spin_sign_agrees_of_same_regular_germ {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g:X→ℝ} (cf:Continuous f) (cg:Continuous g)
    (zero:∀y,g y=0 ↔ f y=0) (germ:∀y,f y=0→g =ᶠ[𝓝 y] f) (non:∃y,f y=0):
    ∀y,0<g y ↔ 0<f y:=by
  let S: Set X:={y|0<g y ↔ 0<f y}
  have near (y:X):∀ᶠ z in 𝓝 y,z∈S ↔ y∈S:=by
    by_cases zf:f y=0
    · filter_upwards [germ y zf] with z hz
      change (0<g z ↔ 0<f z) ↔ (0<g y ↔ 0<f y)
      simp only [hz,(zero y).mpr zf,zf,iff_self]
    · have zg:g y≠0:=fun e=>zf ((zero y).mp e)
      have stable {h:X→ℝ} (ch:Continuous h) (nz:h y≠0):∀ᶠ z in 𝓝 y,0<h z ↔ 0<h y:=by
        rcases lt_or_gt_of_ne nz with neg|pos
        · filter_upwards [ch.continuousAt (Iio_mem_nhds neg)] with z hz
          exact iff_of_false (not_lt_of_ge hz.le) (not_lt_of_ge neg.le)
        · filter_upwards [ch.continuousAt (Ioi_mem_nhds pos)] with z hz
          exact iff_of_true hz pos
      filter_upwards [stable cf zf,stable cg zg] with z sf sg
      exact iff_congr sg sf
  have openS:IsOpen S:=isOpen_iff_mem_nhds.mpr (fun y hy=>(near y).mono (fun z hz=>hz.mpr hy))
  have openC:IsOpen Sᶜ:=isOpen_iff_mem_nhds.mpr (fun y hy=>(near y).mono (fun z hz h=>hy (hz.mp h)))
  obtain ⟨a,za⟩:=non
  have all:S=univ:=(show IsClopen S from ⟨isOpen_compl_iff.mp openC,openS⟩).eq_univ ⟨a,by change 0<g _ ↔ 0<f _;rw [(zero a).mpr za,za]⟩
  intro y
  change y∈S
  rw [all]
  exact mem_univ y

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

theorem spin_boundary_of_compact_regular_sublevel [ConnectedSpace Y] {f:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    (ck:IsCompact (f ⁻¹' Iic 0)) (reg:∀y,f y=0→spinSurfaceRegularAt f y):
    spinRealizedOn E μ sq (f ⁻¹' {0}) 0:=by
  by_cases non:∃y,f y=0
  · let K:=f ⁻¹' Iic 0
    obtain ⟨g,sg,germ,zg,pos,_,mg⟩:=spin_morse_preserving_regular_zero ck f sf reg
    have transfer {h k:Y→ℝ} {y:Y} (loc:h =ᶠ[𝓝 y] k) (rk:spinSurfaceRegularAt k y):spinSurfaceRegularAt h y:=by
      obtain ⟨a,ay,nz⟩:=rk
      let c:=chartAt ℂ a
      have sb:Tendsto c.symm (𝓝 (c y)) (𝓝 y):=by simpa only [c.left_inv ay] using (c.symm.continuousAt (c.map_source ay)).tendsto
      refine ⟨a,ay,?_⟩
      change fderiv ℝ (h ∘ c.symm) (c y)≠0
      rw [(loc.comp_tendsto sb).fderiv_eq (𝕜:=ℝ)]
      exact nz
    have rg (y:Y) (hy:g y=0):spinSurfaceRegularAt g y:=transfer (germ y ((zg y).mp hy)) (reg y ((zg y).mp hy))
    obtain ⟨h,sh,hg,zh,_,mh,sep⟩:=spin_morse_distinct_critical_heights ck g sg mg rg
    have posh:=spin_sign_agrees_of_same_regular_germ sg.continuous sh.continuous zh hg (non.imp (fun y hy=>(zg y).mpr hy))
    have eqK : h ⁻¹' Iic 0=K:=by
      ext y
      change h y≤0 ↔ f y≤0
      simpa only [not_lt] using ((posh y).trans (pos y)).not
    have sweep:=spin_zero_level_of_compact_simple_morse_sublevel E μ sq sh (eqK ▸ ck)
      (fun y hy=>mh y (show y∈K by rw [←eqK]; exact hy)) (eqK ▸ spin_morse_critical_points_finite sh ck mh)
      (eqK ▸ sep) (fun y hy=>transfer (hg y ((zh y).mp hy)) (rg y ((zh y).mp hy)))
    have ez:h ⁻¹' {0}=f ⁻¹' {0}:=Set.ext (fun y=>(zh y).trans (zg y))
    exact ez ▸ sweep
  · have ez:f ⁻¹' {0}=∅:=Set.eq_empty_iff_forall_notMem.mpr (fun y hy=>non ⟨y,hy⟩)
    rw [ez]
    exact spin_empty_has_total_zero E μ sq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_boundary_of_compact_regular_sublevel
