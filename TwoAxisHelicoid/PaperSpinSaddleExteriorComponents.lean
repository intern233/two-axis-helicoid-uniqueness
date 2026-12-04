import TwoAxisHelicoid.PaperSpinMorseExteriorRibbon

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] {f : Y→ℝ} {h a : ℝ}
variable {c : PartialDiffeomorph Rp Rp Y ℂ ∞} (D : SpinMorseExteriorRibbon f h a c)

def SpinMorseExteriorRibbon.Other := {i : D.index // i≠D.active false ∧ i≠D.active true}

def SpinMorseExteriorRibbon.Parameter :=
  (Σ _ : D.Other, OrientationCircle) ⊕ (Bool × Icc (0:ℝ) 1)

instance SpinMorseExteriorRibbon.parameterTopology : TopologicalSpace D.Parameter :=
  inferInstanceAs (TopologicalSpace ((Σ _ : D.Other, OrientationCircle) ⊕ (Bool × Icc (0:ℝ) 1)))

instance SpinMorseExteriorRibbon.parameterCompact : CompactSpace D.Parameter := by
  let _ : Fintype D.index := D.finite
  let _ : Finite D.Other := inferInstanceAs (Finite {i:D.index // i≠D.active false ∧ i≠D.active true})
  exact inferInstanceAs (CompactSpace ((Σ _ : D.Other, OrientationCircle) ⊕ (Bool × Icc (0:ℝ) 1)))

def SpinMorseExteriorRibbon.evaluate : D.Parameter→Y :=
  Sum.elim (fun x=>(D.circles x.1.1).curve.map x.2) (fun x=>(D.arcs x.1).path x.2)

omit [T2Space Y] in
theorem SpinMorseExteriorRibbon.evaluate_continuous : Continuous D.evaluate := by
  apply Continuous.sumElim
  · exact continuous_sigma_iff.mpr (fun i=>(D.circles i.1).curve.map.continuous)
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    exact continuous_iff_continuousAt.mpr (fun x=>((D.arcs i).regular x.1 x.2).smooth.continuousAt.comp continuous_subtype_val.continuousAt)

omit [T2Space Y] in
theorem SpinMorseExteriorRibbon.evaluate_injective : Injective D.evaluate := by
  have circ (i : D.Other) (q : OrientationCircle) : (D.circles i.1).curve.map q∈spinUntouchedSupport D.circles D.active :=
    mem_iUnion.mpr ⟨i,mem_range_self q⟩
  have arc (n : Bool) (t : Icc (0:ℝ) 1) : (D.arcs n).path t∈(D.arcs false).path '' Icc 0 1 ∪ (D.arcs true).path '' Icc 0 1 := by
    cases n
    · exact Or.inl ⟨t.1,t.2,rfl⟩
    · exact Or.inr ⟨t.1,t.2,rfl⟩
  rintro (⟨i,p⟩|⟨b,x⟩) (⟨j,q⟩|⟨e,y⟩) eq
  all_goals simp only [SpinMorseExteriorRibbon.evaluate,Sum.elim_inl,Sum.elim_inr] at eq
  · by_cases H:i=j
    · subst j
      exact congrArg (fun z : OrientationCircle=>(Sum.inl (⟨i,z⟩ : Σ _ : D.Other,OrientationCircle) : D.Parameter)) ((D.circles i.1).injective eq)
    · have ij : i.1≠j.1 := (fun h=>H (Subtype.ext h))
      exact False.elim (disjoint_left.mp (D.separated ij) (mem_range_self p) (eq ▸ mem_range_self q))
  · exact False.elim (disjoint_left.mp D.separateCircles (circ i p) (eq ▸ arc e y))
  · exact False.elim (disjoint_left.mp D.separateCircles (circ j q) (eq.symm ▸ arc b x))
  · by_cases H:b=e
    · subst e
      exact congrArg (fun t : Icc (0:ℝ) 1=>Sum.inr (b,t)) (Subtype.ext ((D.arcs b).injective x.2 y.2 eq))
    · cases b <;> cases e
      · exact False.elim (H rfl)
      · exact False.elim (disjoint_left.mp D.separateArcs ⟨x.1,x.2,rfl⟩ (eq ▸ (show (D.arcs true).path y∈_ from ⟨y.1,y.2,rfl⟩)))
      · exact False.elim (disjoint_left.mp D.separateArcs ⟨y.1,y.2,rfl⟩ (eq.symm ▸ (show (D.arcs true).path x∈_ from ⟨x.1,x.2,rfl⟩)))
      · exact False.elim (H rfl)

omit [T2Space Y] in
theorem SpinMorseExteriorRibbon.evaluate_range : range D.evaluate=(f ⁻¹' {h}) \ spinSaddleCutSquare c a := by
  rw [D.cover]
  ext y
  constructor
  · rintro ⟨(⟨i,t⟩|⟨b,t⟩),rfl⟩
    · exact Or.inl (mem_iUnion.mpr ⟨i,mem_range_self t⟩)
    · cases b
      · exact Or.inr (Or.inl ⟨t.1,t.2,rfl⟩)
      · exact Or.inr (Or.inr ⟨t.1,t.2,rfl⟩)
  · rintro (circ|(a0|a1))
    · obtain ⟨i,q,hq⟩ := mem_iUnion.mp circ
      exact ⟨Sum.inl ⟨i,q⟩,hq⟩
    · obtain ⟨t,ht,rfl⟩ := a0
      exact ⟨Sum.inr (false,⟨t,ht⟩),rfl⟩
    · obtain ⟨t,ht,rfl⟩ := a1
      exact ⟨Sum.inr (true,⟨t,ht⟩),rfl⟩

def SpinMorseExteriorRibbon.components : D.Parameter ≃ₜ ↥((f ⁻¹' {h}) \ spinSaddleCutSquare c a) :=
  D.evaluate_continuous.isClosedEmbedding D.evaluate_injective |>.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr D.evaluate_range)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseExteriorRibbon.components
