import TwoAxisHelicoid.PaperSpinSaddleRightSmoothPatches

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Complex Metric Filter Manifold Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f w:Y→ℝ} {g v:Z→ℝ} {h j s a d:ℝ} {cy:PartialDiffeomorph Rp Rp Y ℂ ∞} {cz:PartialDiffeomorph Rp Rp Z ℂ ∞}
  {I:Type} {sw:Bool} (K:SpinSaddleCutData f w h s a cy) (D:SpinSaddleExteriorCoordinates f h a cy sw I)
  (L:SpinSaddleCutData g v j 1 a cz) (E:SpinSaddleExteriorCoordinates g j a cz true Empty)
variable [T2Space Y] [T2Space Z] [Finite I]

def spinSaddleLeftTrace (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)
    (F:Y×ℝ→ℝ×ℝ) (G:ℝ×ℝ→Y×ℝ) (i:I) (x:spinLocalizedMorseBand f w h d) : Prop :=
  ∃ (θ:ℝ) (t:Icc (-d) d),H x=Sum.inl (⟨i,(θ:OrientationCircle)⟩,t) ∧ F x.1=(θ,t.1) ∧ G (θ,t.1)=x.1

def SpinSaddleLeftSmoothAt (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)
    (x:spinLocalizedMorseBand f w h d) : Prop :=
  ∃ (i:I) (θ:ℝ) (t:Icc (-d) d) (F:Y×ℝ→ℝ×ℝ) (G:ℝ×ℝ→Y×ℝ),
    H x=Sum.inl (⟨i,(θ:OrientationCircle)⟩,t) ∧ F x.1=(θ,t.1) ∧
    ContMDiffAt RI RR ∞ F x.1 ∧ ContMDiffAt RR RI ∞ G (θ,t.1) ∧ ∀ᶠ y in 𝓝 x,spinSaddleLeftTrace H F G i y

theorem spinSaddleSplit_circle_smooth [IsManifold 𝓘(ℂ) ω Y] (ss:s*s=1) (i:I) (q:OrientationCircle) (t:Icc (-d) d) :
    SpinSaddleLeftSmoothAt (spinSaddleSplitHomeomorph K D L E ss d) (K.insertOutside D (Sum.inl ⟨i,q⟩,t)) := by
  obtain ⟨θ,rfl⟩:=QuotientAddGroup.mk_surjective q
  let p:=circleRealParameter (D.circles i).curve.map
  let x:=K.insertOutside D (Sum.inl ⟨i,(θ:OrientationCircle)⟩,t)
  let H:=spinSaddleSplitHomeomorph K D L E ss d
  have hx:H x=Sum.inl (⟨i,(θ:OrientationCircle)⟩,t):=spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inr (Sum.inl ⟨i,(θ:OrientationCircle)⟩,t))
  have spr:SmoothRegularSurfaceGerm p θ:=⟨(D.circles i).smooth _,(D.circles i).curve.regular _⟩
  obtain ⟨u,su,pu⟩:=spinSurfaceArc_ambient_parameter spr
  let F (y:Y×ℝ):=(u y.1,y.2)
  let G (b:ℝ×ℝ):=(p b.1,b.2)
  have xb:x.1.1=p θ:=D.circle_value i (θ:OrientationCircle)
  have us:ContMDiffAt Rp 𝓘(ℝ) ∞ u x.1.1:=xb ▸ su
  have hF:F x.1=(θ,t.1):=Prod.ext ((congrArg u xb).trans pu.self_of_nhds) rfl
  refine ⟨i,θ,t,F,G,hx,hF,(us.comp x.1 contMDiffAt_fst).prodMk contMDiffAt_snd,
    (spr.smooth.comp (θ,t.1) contMDiffAt_fst).prodMk contMDiffAt_snd,?_⟩
  have nearC:∀ᶠ q' in 𝓝 (θ:OrientationCircle),∃ r:ℝ,(r:OrientationCircle)=q' ∧ u (p r)=r:=by
    have J:{r:ℝ|u (p r)=r}∈𝓝 θ:=pu
    obtain ⟨V,hV,Vop,Vt⟩:=_root_.mem_nhds_iff.mp J
    have op:IsOpenMap ((↑):ℝ→OrientationCircle):=QuotientAddGroup.isOpenMap_coe
    filter_upwards [(op V Vop).mem_nhds (mem_image_of_mem _ Vt)] with q' hq
    obtain ⟨r,hr,eq⟩:=hq
    exact ⟨r,eq,hV hr⟩
  apply spinClosedSurjection_eventually (q:=K.insert D d) (K.insert_continuous D d).isClosedMap (K.insert_surjective D d)
  intro y eq
  rcases y with b|b
  · have er:=congrArg H eq
    rw [spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inl b),hx] at er
    cases er
  · have gh:b=(Sum.inl ⟨i,(θ:OrientationCircle)⟩,t):=K.insertOutside_injective D eq
    subst b
    rw [nhds_inr,eventually_map]
    apply spinSaddleOutside_near_circle
    filter_upwards [nearC] with q' hq
    intro t'
    obtain ⟨r,rfl,ur⟩:=hq
    have base:=D.circle_value i (r:OrientationCircle)
    refine ⟨r,t',spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inr (Sum.inl ⟨i,(r:OrientationCircle)⟩,t')),?_,?_⟩
    · exact Prod.ext ((congrArg u base).trans ur) rfl
    · exact Prod.ext base.symm rfl

theorem spinSaddleSplit_smooth_patches [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
    (ss:s*s=1) (d:ℝ) (x:spinLocalizedMorseBand f w h d) :
    SpinSaddleLeftSmoothAt (spinSaddleSplitHomeomorph K D L E ss d) x ∨ SpinSaddleRightSmoothAt (spinSaddleSplitHomeomorph K D L E ss d) x := by
  obtain ⟨p,rfl⟩:=K.insert_surjective D d x
  rcases p with u|⟨(⟨i,q⟩|⟨n,b⟩),t⟩
  · exact Or.inr (spinSaddleSplit_core_smooth K D L E ss u)
  · exact Or.inl (spinSaddleSplit_circle_smooth K D L E ss i q t)
  · exact Or.inr (spinSaddleSplit_strip_smooth K D L E ss n b t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleSplit_smooth_patches
