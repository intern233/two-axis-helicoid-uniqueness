import TwoAxisHelicoid.PaperSpinDefinitePhysicalPatches

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Complex Metric Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinDefinitePieceHeight {I:Type} {d:ℝ} (s:ℝ) :
    SpinSaddleCylinders I d ⊕ closedBall (0:ℂ) (Real.sqrt d) → ℝ :=
  Sum.elim (fun q=>q.2.1) (fun z=>s*‖z.1‖^2)

variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y))
  (sq:IsSurfaceSpinSquare E μ)

include E μ sq in
theorem spin_actual_single_extremum_smooth_disk {f:Y→ℝ} (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) {h s η R:ℝ} (ep:0<η) (rp:0<R)
    (c:PartialDiffeomorph Rp Rp Y ℂ ∞) {p:Y} (ps:p∈c.source) (cz:c p=0) (disk:c.target=ball 0 R)
    (ss:s*s=1) (quad:∀y∈c.source,f y=h+s*‖c y‖^2) (reg:∀y,f y∈Icc (h-η) (h+η) → y≠p → spinSurfaceRegularAt f y) :
    ∃ (I:Type) (_:Finite I) (r:ℝ),0<r ∧ ∀d:ℝ,0<d → d≤r →
      ∃ H:spinPhysicalMorseBand f h d ≃ₜ SpinSaddleCylinders I d ⊕ closedBall (0:ℂ) (Real.sqrt d),
        ∀x,spinDefinitePieceHeight s (H x)=f x.1-h ∧ (SpinPhysicalCirclePatch _ _ _ _ H x ∨ SpinPhysicalRightPatch _ _ _ _ H x) := by
  let a:=R/8
  have ap:0<a:=div_pos rp (by norm_num)
  have room:4*a<R:=by dsimp [a];linarith
  obtain ⟨w,K,near⟩:=spinDefiniteCutWeight_exists c disk ap room ss ps cz quad
  let g:=spinDefiniteLevelShift f w s
  have sg:ContMDiff Rp 𝓘(ℝ) ∞ g:=sf.add (contMDiff_const.mul K.smooth)
  have gr:∀y,g y=h → spinSurfaceRegularAt g y:=K.shifted_regular ps (fun y fy=>reg y (by rw [fy];exact ⟨by linarith,by linarith⟩))
  have sets:g ⁻¹' {h}=(f ⁻¹' {h}) \ c.source:=Set.ext (fun y=>K.shifted_zero y)
  obtain ⟨I,i,u,apr,cover⟩:=spinCompactRegularLevel_smoothCircles E μ sq sg gr
  let D:=spinMorseLevelCircles_of_cover u apr (cover.trans sets)
  have cb:IsCompact (f ⁻¹' Icc (h-η) (h+η)):=(isClosed_Icc.preimage sf.continuous).isCompact
  obtain ⟨B⟩:=spinCriticalBandMotion_exists sf K.smooth K.unit ep cb near reg
  let r:=min (a^2) B.radius
  refine ⟨I,inferInstance,r,lt_min (sq_pos_of_pos ap) B.positive,?_⟩
  intro d dp dr
  have small:=dr.trans (min_le_left ..)
  have bd:=dr.trans (min_le_right ..)
  let b:=B.restrict dp bd
  let H:=spinDefinitePhysicalComponents K D B sf dp small bd
  refine ⟨H,?_⟩
  intro x
  obtain ⟨e,rfl⟩:=H.symm.surjective x
  rw [H.apply_symm_apply]
  rcases e with ⟨⟨i,q⟩,t⟩|z
  · let y:=K.cylinderInsert D (⟨i,q⟩,t)
    have ht:f (b.forward y.1)=h+t.1:=(b.source y.1 y.2).2.2
    refine ⟨?_,Or.inl (spinDefinitePhysical_circle_smooth K D B sf dp small bd i q t)⟩
    change t.1=f (b.forward y.1)-h
    rw [ht,add_sub_cancel_left]
  · let y:=K.diskInsert dp small z
    have ht:f (b.forward y.1)=h+s*‖z.1‖^2:=(b.source y.1 y.2).2.2
    refine ⟨?_,Or.inr (spinDefinitePhysical_disk_smooth K D B sf dp small bd z)⟩
    change s*‖z.1‖^2=f (b.forward y.1)-h
    rw [ht,add_sub_cancel_left]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_single_extremum_smooth_disk
