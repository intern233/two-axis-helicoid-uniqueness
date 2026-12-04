import TwoAxisHelicoid.PaperSpinPhysicalModelCriterion
import TwoAxisHelicoid.PaperSpinRegularBandCylinder
import TwoAxisHelicoid.PaperSpinMorseLevelCircleParameters

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Bundle Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)

variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  {g:Y→ℝ} {d:ℝ} {I:Type} (D:SpinMorseLevelCircles (g ⁻¹' {-d}) I) (B:SpinRegularBandProduct g (-d) d) (sg:ContMDiff Rp 𝓘(ℝ) ∞ g)

def spinRegularCircleBand : (g ⁻¹' Icc (-d) d) ≃ₜ SpinSaddleCylinders I d ⊕ ↥(∅:Set ℂ) :=
  (((D.param.prodCongr (Homeomorph.refl _)).trans (B.cylinder sg)).symm).trans (Homeomorph.sumEmpty _ _).symm

omit [T2Space Y] in
theorem spinRegularCircleBand_smooth [IsManifold 𝓘(ℂ) ω Y] (i:I) (q:OrientationCircle) (t:Icc (-d) d) :
    let H:=spinRegularCircleBand D B sg
    SpinPhysicalCirclePatch _ _ _ _ H (H.symm (Sum.inl (⟨i,q⟩,t))) := by
  obtain ⟨θ,rfl⟩:=QuotientAddGroup.mk_surjective q
  let p:=circleRealParameter (D.circles i).curve.map
  have sr:SmoothRegularSurfaceGerm p θ:=⟨(D.circles i).smooth _,(D.circles i).curve.regular _⟩
  obtain ⟨u,su,pu⟩:=spinSurfaceArc_ambient_parameter sr
  let F (y:Y):=(u (B.backward y),g y)
  let G (b:ℝ×ℝ):=B.forward (p b.1,b.2)
  let H:=spinRegularCircleBand D B sg
  have ge (r:ℝ):g (p r)= -d:=D.value i (r:OrientationCircle) ▸ (D.param ⟨i,(r:OrientationCircle)⟩).2
  have gtime (r:ℝ) (e:Icc (-d) d):g (G (r,e.1))=e.1:=(B.source _ _ (ge r) e.2).2.2
  have inv (r:ℝ) (e:Icc (-d) d):B.backward (G (r,e.1))=p r:=B.backward_forward (ge r) e.2
  have build (r:ℝ) (e:Icc (-d) d):(H.symm (Sum.inl (⟨i,(r:OrientationCircle)⟩,e))).1=G (r,e.1):=
    congrArg (fun y=>B.forward (y,e.1)) (D.value i _)
  apply spinPhysicalCirclePatch_of_parameter H i θ t F G build
  · filter_upwards [pu] with r hr
    intro e
    change (u (B.backward (G (r,e.1))),g (G (r,e.1)))=(r,e.1)
    rw [inv,gtime]
    exact Prod.ext hr rfl
  · have ht:g (G (θ,t.1))∈Icc (-d) d:=by rw [gtime];exact t.2
    have su':ContMDiffAt Rp 𝓘(ℝ) ∞ u (B.backward (G (θ,t.1))):=inv θ t ▸ su
    exact (su'.comp _ (B.backward_smooth sg ht)).prodMk (sg _)
  · let P (b:ℝ×ℝ):=(p b.1,b.2)
    have sm:ContMDiffAt RR RI ∞ P (θ,t.1):=(sr.smooth.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    have sg':ContMDiffAt RI Rp ∞ B.forward (P (θ,t.1)):=B.forward_smooth (ge θ) t.2
    exact sg'.comp _ sm

variable [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y))
  (sq:IsSurfaceSpinSquare E μ)
include E μ sq in
theorem spin_actual_regular_smooth_cylinders {f:Y→ℝ} (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) {h d:ℝ} (dp:0<d)
    (reg:∀y,y∈spinPhysicalMorseBand f h d → spinSurfaceRegularAt f y) :
    ∃(J:Type) (_:Finite J) (H:spinPhysicalMorseBand f h d ≃ₜ SpinSaddleCylinders J d ⊕ ↥(∅:Set ℂ)),
      ∀x,(H x).elim (fun q=>q.2.1) (fun z=>False.elim z.2)=f x.1-h ∧ SpinPhysicalCirclePatch _ _ _ _ H x := by
  let g (y:Y):=f y+(-h)
  have gs:ContMDiff Rp 𝓘(ℝ) ∞ g:=sf.add contMDiff_const
  have sets:(g ⁻¹' Icc (-d) d)=spinPhysicalMorseBand f h d:=by ext y;change g y∈Icc (-d) d ↔ |f y-h|≤d;rw [abs_le];rfl
  have good (y:Y) (mem:g y∈Icc (-d) d):spinSurfaceRegularAt g y:=by
    apply (spin_height_constant_germ_regular (f:=f) (g:=g) (d:= -h) Filter.EventuallyEq.rfl).mpr
    exact reg y (sets ▸ (show y∈g ⁻¹' Icc (-d) d from mem))
  obtain ⟨J,i,⟨D⟩⟩:=spinActualRegularMorseCircles E μ sq gs (fun y eq=>good y (eq ▸ (left_mem_Icc.mpr (by linarith : -d≤d))))
  have cp:IsCompact (g ⁻¹' Icc (-d) d):=(isClosed_Icc.preimage gs.continuous).isCompact
  obtain ⟨B⟩:=spinCompactRegularBandProduct gs cp good
  rw [←sets]
  let H:=spinRegularCircleBand D B gs
  refine ⟨J,i,H,?_⟩
  intro x
  obtain ⟨p,rfl⟩:=H.symm.surjective x
  rw [H.apply_symm_apply]
  rcases p with ⟨⟨j,q⟩,t⟩|z
  · have zz: g (D.param ⟨j,q⟩).1= -d:=(D.param ⟨j,q⟩).2
    have time:= (B.source _ _ zz t.2).2.2
    refine ⟨time.symm,?_⟩
    exact spinRegularCircleBand_smooth D B gs j q t
  · exact False.elim z.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_regular_smooth_cylinders
