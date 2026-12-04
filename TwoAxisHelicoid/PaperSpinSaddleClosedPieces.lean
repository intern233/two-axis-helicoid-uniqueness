import TwoAxisHelicoid.PaperSpinSaddleExteriorComponents
import TwoAxisHelicoid.PaperSpinActualMorseSaddleBlock

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Complex Filter Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

abbrev SpinMorseExteriorParameters (I:Type) := (Σ _:I,OrientationCircle) ⊕ (Bool × Icc (0:ℝ) 1)

structure SpinSaddleExteriorCoordinates {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (f:Y→ℝ) (h a:ℝ) (c:PartialDiffeomorph Rp Rp Y ℂ ∞) (sw:Bool) (I:Type) where
  smoothing : ℝ
  circles : I→SpinEmbeddedCircle Y
  arcs : let A:=spinSaddlePhysicalArm c a smoothing true
         ∀ n,SpinExteriorArc (A n) (A (if sw then !n else n)) a
  outside : SpinMorseExteriorParameters I ≃ₜ ↥((f ⁻¹' {h}) \ spinSaddleCutSquare c a)
  circle_value : ∀i t,(outside (Sum.inl ⟨i,t⟩)).1=(circles i).curve.map t
  arc_value : ∀n t,(outside (Sum.inr (n,t))).1=(arcs n).path t

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def SpinMorseExteriorRibbon.coordinates [T2Space Y] {f:Y→ℝ} {h a:ℝ}
    {c:PartialDiffeomorph Rp Rp Y ℂ ∞} (D:SpinMorseExteriorRibbon f h a c) :
    SpinSaddleExteriorCoordinates f h a c D.switched D.Other where
  smoothing:=D.smoothing
  circles i:=D.circles i.1
  arcs:=D.arcs
  outside:=D.components
  circle_value _ _:=rfl
  arc_value _ _:=rfl

def spinSaddleClosedCore (s a d:ℝ) : Set (ℂ × ℝ) :=
  {v | spinMorseCrossRadius v.1≤3*a ∧ |v.2|≤d ∧ s*(v.1.re^2-v.1.im^2)=spinMorseBlockWeight a v.1*v.2}

theorem spinSaddleClosedCore_compact (s a d:ℝ) : IsCompact (spinSaddleClosedCore s a d) := by
  have H:= (spinMorseSquare_compact (3*a)).prod (isCompact_Icc (a:= -d) (b:=d))
  have c1:Continuous (fun v:ℂ×ℝ=>s*(v.1.re^2-v.1.im^2)):=
    continuous_const.mul (((continuous_re.comp continuous_fst).pow 2).sub ((continuous_im.comp continuous_fst).pow 2))
  have c2:Continuous (fun v:ℂ×ℝ=>spinMorseBlockWeight a v.1*v.2):=
    ((spinMorseBlockWeight_smooth a).continuous.comp continuous_fst).mul continuous_snd
  have eq:spinSaddleClosedCore s a d=({z:ℂ|spinMorseCrossRadius z≤3*a} ×ˢ Icc (-d) d) ∩ {v|s*(v.1.re^2-v.1.im^2)=spinMorseBlockWeight a v.1*v.2}:=by
    ext v
    change _ ∧ |v.2|≤d ∧ _ ↔ (_ ∧ v.2∈Icc (-d) d) ∧ _
    simp only [abs_le,mem_ofPred_eq,mem_Icc,and_assoc]
  rw [eq]
  exact H.inter_right (isClosed_eq c1 c2)

instance spinSaddleClosedCoreCompact (s a d:ℝ) : CompactSpace (spinSaddleClosedCore s a d) :=
  isCompact_iff_compactSpace.mp (spinSaddleClosedCore_compact s a d)

structure SpinSaddleCutData (f w:Y→ℝ) (h s a:ℝ) (c:PartialDiffeomorph Rp Rp Y ℂ ∞) where
  R : ℝ
  disk : ball 0 R ⊆ c.target
  positive : 0<a
  room : 6*a<R
  quadratic : ∀y∈c.source,f y=h+s*((c y).re^2-(c y).im^2)
  local_weight : ∀y∈c.source,w y=spinMorseBlockWeight a (c y)
  zero : ∀y∉spinSaddleCutSquare c a,w y=0

theorem spinSaddleCutData_of_weight {f w:Y→ℝ} {h s a R:ℝ} (c:PartialDiffeomorph Rp Rp Y ℂ ∞)
    (disk:c.target=ball 0 R) (ap:0<a) (room:6*a<R)
    (quad:∀y∈c.source,f y=h+s*((c y).re^2-(c y).im^2)) (weight:∀y∈c.source,w y=spinMorseBlockWeight a (c y))
    (out:∀y∉spinMorseClosedSquare c (2*a),w y=0) : Nonempty (SpinSaddleCutData f w h s a c) := by
  refine ⟨R,disk ▸ Subset.rfl,ap,room,quad,weight,?_⟩
  intro y hy
  apply out
  intro bad
  obtain ⟨ys,sm⟩:=(spinMorseClosedSquare_iff c disk (r:=2*a) (by linarith) y).mp bad
  have m:=max_le_iff.mp sm
  exact hy ⟨ys,by linarith [m.1],by linarith [m.2]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseExteriorRibbon.coordinates
#print axioms TwoAxisHelicoid.Paper.spinSaddleClosedCore_compact
