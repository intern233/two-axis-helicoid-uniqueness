import TwoAxisHelicoid.PaperSpinActualSaddleSmoothPants
import TwoAxisHelicoid.PaperSpinActualExtremumSmoothDisk
import TwoAxisHelicoid.PaperSpinRegularHeightCircleBands

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Filter Topology Function Bundle Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

inductive SpinMorsePlaneKind | regular | extremum | saddle deriving DecidableEq

def SpinMorsePlaneKind.region (k:SpinMorsePlaneKind) (d:ℝ) : Set ℂ :=
  match k with
  | .regular=>∅
  | .extremum=>closedBall 0 (Real.sqrt d)
  | .saddle=>spinPhysicalMorseBand spinPlanarMorseHeight 0 d

def SpinMorsePlaneKind.height (k:SpinMorsePlaneKind) (s:ℝ) (z:ℂ) : ℝ :=
  match k with
  | .regular=>0
  | .extremum=>s*‖z‖^2
  | .saddle=>s*spinPlanarMorseHeight z

def SpinMorsePlaneKind.read (k:SpinMorsePlaneKind) {I:Type} {d:ℝ} (s:ℝ) :
    (SpinSaddleCylinders I d ⊕ k.region d) → ℝ := Sum.elim (fun q=>q.2.1) (fun z=>k.height s z.1)

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinMorseBandPicture (f:Y→ℝ) (h d:ℝ) where
  index : Type
  [finite_index : Finite index]
  kind : SpinMorsePlaneKind
  sign : ℝ
  sign_sq : sign*sign=1
  small_saddle : kind=.saddle → d<1/4
  parametrization : spinPhysicalMorseBand f h d ≃ₜ SpinSaddleCylinders index d ⊕ kind.region d
  level : ∀x,kind.read sign (parametrization x)=f x.1-h
  smooth : ∀x,SpinPhysicalCirclePatch _ _ _ _ parametrization x ∨ SpinPhysicalRightPatch _ _ _ _ parametrization x

variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)
include E μ sq in
theorem spinMorseBandPicture_regular {f:Y→ℝ} (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) {h d:ℝ} (dp:0<d)
    (reg:∀y,y∈spinPhysicalMorseBand f h d → spinSurfaceRegularAt f y) : Nonempty (SpinMorseBandPicture f h d) := by
  obtain ⟨J,i,H,cert⟩:=spin_actual_regular_smooth_cylinders E μ sq sf dp reg
  refine ⟨J,.regular,1,one_mul _,(by intro ht;cases ht),H,?_,fun x=>Or.inl (cert x).2⟩
  intro x
  have ht:=(cert x).1
  cases eq:H x with
  | inl p=>rwa [eq] at ht
  | inr z=>exact False.elim z.2

include E μ sq in
theorem spinMorseBandPicture_critical {f:Y→ℝ} (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) {h s t η R:ℝ} (ep:0<η) (rp:0<R)
    (c:PartialDiffeomorph Rp Rp Y ℂ ∞) {p:Y} (ps:p∈c.source) (cz:c p=0) (disk:c.target=ball 0 R)
    (ss:s*s=1) (tt:t*t=1) (quad:∀y∈c.source,f y=h+s*(c y).re^2+t*(c y).im^2)
    (reg:∀y,f y∈Icc (h-η) (h+η) → y≠p → spinSurfaceRegularAt f y) :
    ∃r:ℝ,0<r ∧ ∀d:ℝ,0<d → d≤r → Nonempty (SpinMorseBandPicture f h d) := by
  have same:t=s ∨ t= -s:=by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simp only [pow_two,ss,tt]
  rcases same with rfl|eq
  · have qm (y:Y) (ys:y∈c.source):f y=h+t*‖c y‖^2:=by rw [quad y ys,Complex.sq_norm,Complex.normSq_apply];ring
    obtain ⟨J,i,r,rr,build⟩:=spin_actual_single_extremum_smooth_disk E μ sq sf ep rp c ps cz disk tt qm reg
    refine ⟨r,rr,?_⟩
    intro d dp small
    obtain ⟨H,Hc⟩:=build d dp small
    exact ⟨J,.extremum,t,tt,(by intro ht;cases ht),H,fun x=>(Hc x).1,fun x=>(Hc x).2⟩
  · have qm (y:Y) (ys:y∈c.source):f y=h+s*((c y).re^2-(c y).im^2):=by rw [quad y ys,eq];ring
    obtain ⟨J,i,k,r,ks,rr,tiny,build⟩:=spin_actual_single_saddle_smooth_pants E μ sq sf ep rp c ps cz disk ss qm reg
    refine ⟨r,rr,?_⟩
    intro d dp small
    obtain ⟨H,Hc⟩:=build d dp small
    refine ⟨J,.saddle,k,ks,fun _=>small.trans_lt tiny,H,?_,fun x=>(Hc x).2⟩
    intro x
    have ht:=(Hc x).1
    cases eq:H x with
    | inl p=>rwa [eq] at ht
    | inr z=>
      change k*spinPlanarMorseHeight z.1=f x.1-h
      simpa only [eq,spinSaddlePhysicalHeight,Sum.elim_inr,sub_zero] using ht
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseBandPicture_critical
