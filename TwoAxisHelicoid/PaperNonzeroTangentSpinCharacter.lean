import TwoAxisHelicoid.PaperHomologyLoopGeneration
import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding

/-! Spin monodromy intrinsically on the actual nonzero tangent bundle in every genus. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The nonzero part of the actual complex tangent bundle, with its subspace topology. -/
abbrev SurfaceNonzeroTangent (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] :=
  {v : TangentBundle 𝓘(ℂ) Y // v.2≠0}

def nonzeroTangentProjection : C(SurfaceNonzeroTangent Y,Y) :=
  ⟨fun v => v.1.1,(FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℂ))).comp continuous_subtype_val⟩

/-- Pull the actual smooth spin line to the nonzero tangent bundle. -/
abbrev TangentSpinFiber (E : Y → Type*) :=
  (nonzeroTangentProjection : C(SurfaceNonzeroTangent Y,Y)) *ᵖ E

instance tangentSpinPullback_addCommGroup (E : Y → Type*) [∀ b,AddCommGroup (E b)] :
    ∀ v, AddCommGroup (TangentSpinFiber E v) :=
  fun v => inferInstanceAs (AddCommGroup (E v.1.1))

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)

def tangentSpinSquare (p : Bundle.TotalSpace ℂ (TangentSpinFiber E)) : ℂ :=
  (show ℂ →L[ℂ] ℂ from (μ ⟨p.1.1.1,p.2⟩).2) p.1.1.2

include hμ in
theorem tangentSpinSquare_continuous : Continuous (tangentSpinSquare E μ) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let y₀ := p₀.1.1.1
  let k := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y:=Y)) y₀
  let t := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀
  let γ := (nonzeroTangentProjection : C(SurfaceNonzeroTangent Y,Y))
  have hμc : Continuous (fun p : Bundle.TotalSpace ℂ (TangentSpinFiber E) => μ ⟨γ p.1,p.2⟩) :=
    hμ.2.2.2.continuous.comp (Pullback.continuous_lift ℂ E γ)
  have hk : ContinuousAt (fun p : Bundle.TotalSpace ℂ (TangentSpinFiber E) => (k (μ ⟨γ p.1,p.2⟩)).2) p₀ := by
    have h := ((FiberBundle.continuousAt_totalSpace (ℂ →L[ℂ] ℂ) _).mp
      (hμc.continuousAt (x:=p₀))).2
    have hb : (μ ⟨γ p₀.1,p₀.2⟩).1=y₀ := hμ.1 _
    simpa only [k,hb] using h
  have hc : Continuous (fun p : Bundle.TotalSpace ℂ (TangentSpinFiber E) => p.1.1) :=
    continuous_subtype_val.comp (FiberBundle.continuous_proj ℂ (TangentSpinFiber E))
  have ht : ContinuousAt (fun p : Bundle.TotalSpace ℂ (TangentSpinFiber E) => (t p.1.1).2) p₀ :=
    ((FiberBundle.continuousAt_totalSpace ℂ _).mp (hc.continuousAt (x:=p₀))).2
  have hev := isBoundedBilinearMap_apply.continuous.continuousAt.comp (hk.prodMk ht)
  have hs : ∀ᶠ p : Bundle.TotalSpace ℂ (TangentSpinFiber E) in 𝓝 p₀, γ p.1 ∈ (chartAt ℂ y₀).source :=
    (γ.continuous.comp (FiberBundle.continuous_proj ℂ (TangentSpinFiber E))).continuousAt
      ((chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀))
  apply hev.congr_of_eventuallyEq
  filter_upwards [hs] with p hp
  let y := γ p.1
  let η : SurfaceCanonicalFiber y := (μ ⟨y,p.2⟩).2
  have hη : μ ⟨y,p.2⟩=⟨y,η⟩ := Bundle.TotalSpace.ext (hμ.1 _) (heq_of_eq rfl)
  change tangentSpinSquare E μ p=(k (μ ⟨y,p.2⟩)).2 (t p.1.1).2
  rw [hη]
  exact (cotangent_tangent_triv_apply hp η p.1.1.2).symm

include hμ in
theorem tangentSpinSquare_hom (x : SurfaceNonzeroTangent Y) (a : ℂ) (v : TangentSpinFiber E x) :
    tangentSpinSquare E μ ⟨x,a • v⟩=a^2*tangentSpinSquare E μ ⟨x,v⟩ := by
  exact congrArg (fun f : ℂ →L[ℂ] ℂ => f (show ℂ from x.1.2)) (hμ.2.1 x.1.1 a v)

include hμ in
theorem tangentSpinSquare_surjective (x : SurfaceNonzeroTangent Y) :
    Function.Surjective (fun v : TangentSpinFiber E x => tangentSpinSquare E μ ⟨x,v⟩) := by
  intro c
  let y := x.1.1
  let w₀ : ℂ := x.1.2
  let η : SurfaceCanonicalFiber y := (c / w₀) • ContinuousLinearMap.id ℂ ℂ
  obtain ⟨w,hw⟩ := hμ.2.2.1 ⟨y,η⟩
  have hb : w.1=y := (hμ.1 w).symm.trans (congrArg Bundle.TotalSpace.proj hw)
  let v : E y := hb ▸ w.2
  have htransport {b d : Y} (e : b=d) (v : E b) :
      (⟨d,e ▸ v⟩ : Bundle.TotalSpace ℂ E)=⟨b,v⟩ := by cases e; rfl
  have hw' : μ ⟨y,v⟩=⟨y,η⟩ := (congrArg μ (htransport hb w.2)).trans hw
  have hf := congrArg (fun h : SurfaceCotangentTotal (Y:=Y) => (show ℂ →L[ℂ] ℂ from h.2)) hw'
  refine ⟨v,?_⟩
  change (show ℂ →L[ℂ] ℂ from (μ ⟨y,v⟩).2) x.1.2=c
  rw [hf]
  change (c/w₀)*w₀=c
  exact div_mul_cancel₀ c (show w₀≠0 from x.2)

/-- The spin line induces one linear character of the actual mod-two singular first homology
of the punctured tangent bundle, independently of a choice of curve. -/
def surfaceTangentSpinCharacter : geometricSingularH1 (SurfaceNonzeroTangent Y) ⟶ spinCoefficient :=
  let P := TangentSpinFiber E
  let Q := tangentSpinSquare E μ
  let hom := tangentSpinSquare_hom E μ hμ
  let sur := tangentSpinSquare_surjective E μ hμ
  doubleCoverMonodromyH1 (quadraticLineRootProjection P Q)
    (quadraticLineRootProjection_isCoveringMap P Q (tangentSpinSquare_continuous E μ hμ) hom sur)
    (quadraticLineRootProjection_surjective P Q sur)
    (quadraticLineRootDeck_free P Q hom) (quadraticLineRootProjection_fibers P Q hom sur)

def regularCurveTangentLoop (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    Path (⟨surfaceCurveVelocityField u sm 0,reg 0⟩ : SurfaceNonzeroTangent Y)
         (⟨surfaceCurveVelocityField u sm 0,reg 0⟩ : SurfaceNonzeroTangent Y) where
  toFun s := ⟨surfaceCurveVelocityField u sm s, reg s.1⟩
  continuous_toFun := (surfaceCurveVelocityField u sm).continuous.subtype_mk _
  source' := rfl
  target' := Subtype.ext (surfaceCurveVelocityField_closed u sm)

def regularCurveTangentH1 (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) : geometricSingularH1 (SurfaceNonzeroTangent Y) :=
  geometricLoopHomologyClass (regularCurveTangentLoop u sm reg)

theorem regularCurveTangentH1_projection (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    geometricSingularH1Map nonzeroTangentProjection (regularCurveTangentH1 u sm reg)=
      geometricCircleHomologyClass u := by
  rw [regularCurveTangentH1,geometricLoopHomologyClass_map]
  rfl

/-- On every regular closed curve, the spin quadratic winding from the original smooth spin
line is one plus this linear character of its true tangent-lift class. -/
theorem surfaceCurveSpinValue_eq_tangent_character (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    surfaceCurveSpinValue E μ hμ u sm reg =
      surfaceTangentSpinCharacter E μ hμ (regularCurveTangentH1 u sm reg)+1 := by
  let γ := (nonzeroTangentProjection : C(SurfaceNonzeroTangent Y,Y))
  let L := regularCurveTangentLoop u sm reg
  let P := TangentSpinFiber E
  let Q := tangentSpinSquare E μ
  let proj := quadraticLineRootProjection P Q
  let hom := tangentSpinSquare_hom E μ hμ
  let sur := tangentSpinSquare_surjective E μ hμ
  let hp := quadraticLineRootProjection_isCoveringMap P Q (tangentSpinSquare_continuous E μ hμ) hom sur
  let hs := quadraticLineRootProjection_surjective P Q sur
  obtain ⟨a,ha⟩ := hs (L 0)
  have ha' : L 0=proj a := ha.symm
  let F := hp.liftPath L a (L.source.symm.trans ha')
  have hF (s : unitInterval) : proj (F s)=L s :=
    congrFun (hp.liftPath_lifts L a (L.source.symm.trans ha')) s
  let g : C(unitInterval,Bundle.TotalSpace ℂ E) := ⟨fun s => ⟨γ (F s).1.1,(F s).1.2⟩,
    (Pullback.continuous_lift ℂ E γ).comp (continuous_subtype_val.comp F.continuous)⟩
  have hb (s : unitInterval) : (g s).1=u (s.1 : OrientationCircle) := congrArg γ (hF s)
  have ho (s : unitInterval) : (show ℂ →L[ℂ] ℂ from (μ (g s)).2) (surfaceCurveVelocity u s.1)=1 := by
    have h := (F s).2
    change (show ℂ →L[ℂ] ℂ from (μ (g s)).2) (proj (F s)).1.2=1 at h
    have ev : (show ℂ from (proj (F s)).1.2)=surfaceCurveVelocity u s.1 :=
      congrArg (fun v : SurfaceNonzeroTangent Y => (show ℂ from v.1.2)) (hF s)
    exact (congrArg (fun w : ℂ => (show ℂ →L[ℂ] ℂ from (μ (g s)).2) w) ev).symm.trans h
  have hends : proj (F 1)=proj (F 0) := (hF 1).trans (L.target.trans (L.source.symm.trans (hF 0).symm))
  have iffEnds : F 1=F 0 ↔ g 1=g 0 := by
    constructor
    · intro h
      exact congrArg (fun v : QuadraticLineRoots P Q => (⟨γ v.1.1,v.1.2⟩ : Bundle.TotalSpace ℂ E)) h
    · intro h
      apply Subtype.ext
      exact Bundle.TotalSpace.ext hends (Bundle.TotalSpace.ext_iff.mp h).2
  rw [surfaceCurveSpinValue_eq_velocity_root_monodromy E μ hμ u sm reg g hb ho]
  have ch := doubleCoverMonodromyH1_loop proj hp hs (quadraticLineRootDeck_free P Q hom)
    (quadraticLineRootProjection_fibers P Q hom sur) L F hF
  change doubleCoverFiberDiff (g 1) (g 0)+1= _+1
  change surfaceTangentSpinCharacter E μ hμ (regularCurveTangentH1 u sm reg)=
    doubleCoverFiberDiff (F 1) (F 0) at ch
  rw [ch]
  classical
  simp [doubleCoverFiberDiff,iffEnds]

/-- Half the angle of one clockwise turn, used as a complex compensating spin lift. -/
def tangentTurnHalfPhase (s : unitInterval) : ℂ :=
  Complex.exp (-(Real.pi * (s.1 : ℝ) : ℝ) * Complex.I)

theorem tangentTurnHalfPhase_continuous : Continuous tangentTurnHalfPhase := by
  unfold tangentTurnHalfPhase
  fun_prop

@[simp] theorem tangentTurnHalfPhase_zero : tangentTurnHalfPhase 0=1 := by
  simp [tangentTurnHalfPhase]

@[simp] theorem tangentTurnHalfPhase_one : tangentTurnHalfPhase 1= -1 := by
  simp [tangentTurnHalfPhase,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]

theorem tangentTurnHalfPhase_nonzero (s : unitInterval) : tangentTurnHalfPhase s ≠ 0 :=
  Complex.exp_ne_zero _

/-- The complex multiplier of the positive geometric full turn of a tangent vector. -/
def tangentTurnPhase (s : unitInterval) : ℂ := ((tangentTurnHalfPhase s)^2)⁻¹

theorem tangentTurnPhase_formula (s : unitInterval) :
    tangentTurnPhase s=Complex.exp (((2*Real.pi)*s.1 : ℝ)*Complex.I) := by
  unfold tangentTurnPhase tangentTurnHalfPhase
  rw [← Complex.exp_nat_mul,← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem tangentTurnPhase_continuous : Continuous tangentTurnPhase :=
  (tangentTurnHalfPhase_continuous.pow 2).inv₀ (fun s => pow_ne_zero _ (tangentTurnHalfPhase_nonzero s))

@[simp] theorem tangentTurnPhase_zero : tangentTurnPhase 0=1 := by simp [tangentTurnPhase]
@[simp] theorem tangentTurnPhase_one : tangentTurnPhase 1=1 := by simp [tangentTurnPhase]

/-- One true positive rotation in a single punctured tangent fiber. -/
def surfaceTangentFiberTurn (x : SurfaceNonzeroTangent Y) : Path x x where
  toFun s := ⟨⟨x.1.1,tangentTurnPhase s • x.1.2⟩,
    smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (tangentTurnHalfPhase_nonzero s))) x.2⟩
  continuous_toFun := ((FiberBundle.continuous_totalSpaceMk ℂ (TangentSpace 𝓘(ℂ)) x.1.1).comp
    (tangentTurnPhase_continuous.smul continuous_const)).subtype_mk _
  source' := by apply Subtype.ext; change (⟨x.1.1,tangentTurnPhase 0 • x.1.2⟩ : TangentBundle 𝓘(ℂ) Y)=x.1; rw [tangentTurnPhase_zero,one_smul]
  target' := by apply Subtype.ext; change (⟨x.1.1,tangentTurnPhase 1 • x.1.2⟩ : TangentBundle 𝓘(ℂ) Y)=x.1; rw [tangentTurnPhase_one,one_smul]

def surfaceTangentFiberClass (x : SurfaceNonzeroTangent Y) : geometricSingularH1 (SurfaceNonzeroTangent Y) :=
  geometricLoopHomologyClass (surfaceTangentFiberTurn x)

theorem surfaceTangentFiberClass_projects_zero (x : SurfaceNonzeroTangent Y) :
    geometricSingularH1Map nonzeroTangentProjection (surfaceTangentFiberClass x)=0 := by
  rw [surfaceTangentFiberClass,geometricLoopHomologyClass_map]
  have e : (surfaceTangentFiberTurn x).map nonzeroTangentProjection.continuous=Path.refl x.1.1 := by ext; rfl
  rw [e]
  exact generalLoopClass_refl x.1.1

/-- The spin character of one positive fiber turn is nontrivial. A compensated spin lift follows
the explicit negative half turn, and its endpoint is the other sheet. -/
theorem surfaceTangentSpinCharacter_fiber (x : SurfaceNonzeroTangent Y) :
    surfaceTangentSpinCharacter E μ hμ (surfaceTangentFiberClass x)=1 := by
  let P := TangentSpinFiber E
  let Q := tangentSpinSquare E μ
  let γ := (nonzeroTangentProjection : C(SurfaceNonzeroTangent Y,Y))
  let hom := tangentSpinSquare_hom E μ hμ
  let sur := tangentSpinSquare_surjective E μ hμ
  let T := surfaceTangentFiberTurn x
  obtain ⟨a,ha⟩ := sur x 1
  let spin : E x.1.1 := a
  let F₀ : unitInterval → Bundle.TotalSpace ℂ P :=
    fun s => ⟨T s,tangentTurnHalfPhase s • spin⟩
  have hF₀ (s : unitInterval) : Q (F₀ s)=1 := by
    let v : ℂ := x.1.2
    let η := (show ℂ →L[ℂ] ℂ from (μ ⟨x.1.1,spin⟩).2)
    have hη : η v=1 := ha
    calc
      Q (F₀ s) = (tangentTurnHalfPhase s ^ 2) * Q ⟨T s,spin⟩ := hom (T s) (tangentTurnHalfPhase s) spin
      _ = (tangentTurnHalfPhase s ^ 2) * (η (tangentTurnPhase s • v)) := rfl
      _ = 1 := by rw [map_smul,hη,smul_eq_mul,mul_one,tangentTurnPhase,
                    mul_inv_cancel₀ (pow_ne_zero 2 (tangentTurnHalfPhase_nonzero s))]
  have cf : Continuous F₀ := by
    apply (inducing_pullbackTotalSpaceEmbedding ℂ E γ).continuous_iff.mpr
    have cg := (complexLineScale_continuous E).comp
      (tangentTurnHalfPhase_continuous.prodMk (continuous_const (y := (⟨x.1.1,a⟩ : Bundle.TotalSpace ℂ E))))
    exact T.continuous.prodMk cg
  let F : C(unitInterval,QuadraticLineRoots P Q) := ⟨fun s => ⟨F₀ s,hF₀ s⟩,cf.subtype_mk _⟩
  have hends : F 1=quadraticLineRootDeck P Q hom (F 0) := by
    apply Subtype.ext
    apply Bundle.TotalSpace.ext (T.target.trans T.source.symm)
    change HEq (tangentTurnHalfPhase 1 • spin)
      (-(tangentTurnHalfPhase 0 • spin))
    simp only [tangentTurnHalfPhase_one,tangentTurnHalfPhase_zero,neg_one_smul,one_smul,heq_eq_eq]
  have ch := doubleCoverMonodromyH1_loop (quadraticLineRootProjection P Q)
    (quadraticLineRootProjection_isCoveringMap P Q (tangentSpinSquare_continuous E μ hμ) hom sur)
    (quadraticLineRootProjection_surjective P Q sur) (quadraticLineRootDeck_free P Q hom)
    (quadraticLineRootProjection_fibers P Q hom sur) T F (fun _ => rfl)
  change surfaceTangentSpinCharacter E μ hμ (surfaceTangentFiberClass x)=doubleCoverFiberDiff (F 1) (F 0) at ch
  rw [ch,hends,doubleCoverFiberDiff_deck (quadraticLineRootDeck_free P Q hom)]
end TwoAxisHelicoid.Paper
