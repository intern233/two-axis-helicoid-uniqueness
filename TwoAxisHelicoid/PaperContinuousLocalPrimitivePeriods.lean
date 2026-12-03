import TwoAxisHelicoid.SimplyConnectedLocalPrimitives
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocallyConstant.Basic
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology
noncomputable section

/-- Local additive primitives, as obtained by integrating a closed form
in its coordinate disks. The transition differences are locally constant. -/
structure LocalComplexPrimitiveSystem (M ι:Type*) [TopologicalSpace M] where
  domain : ι→Set M
  open_domain : ∀ i,IsOpen (domain i)
  index : M→ι
  cover : ∀ x,x∈domain (index x)
  primitive : ι→M→ℂ
  overlap : ∀ i j x,x∈domain i∩domain j → ∀ᶠ y in 𝓝 x,
    primitive i y-primitive j y=primitive i x-primitive j x

namespace LocalComplexPrimitiveSystem
variable {M ι:Type*} [TopologicalSpace M] (A:LocalComplexPrimitiveSystem M ι)

/-- A primitive developed along a continuous parameter family. -/
def Develops {B:Type*} [TopologicalSpace B] (p:B→M) (f:B→ℂ):Prop:=
  ∀ i x,p x∈A.domain i → ∀ᶠ y in 𝓝 x,
    f y-A.primitive i (p y)=f x-A.primitive i (p x)

theorem exists_development {B:Type*} [TopologicalSpace B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (p:B→M) (pc:Continuous p) (x:B):∃ f:B→ℂ,A.Develops p f:=by
  exact simply_connected_glue_local_primitives x (fun i=>p ⁻¹' A.domain i) (fun i=>(A.open_domain i).preimage pc)
    (A.index ∘ p) (fun x=>A.cover (p x)) (fun i=>A.primitive i ∘ p)
    (fun i j x hx=>pc.continuousAt.eventually (A.overlap i j (p x) hx))

theorem development_comp {B C:Type*} [TopologicalSpace B] [TopologicalSpace C]
    {p:B→M} {f:B→ℂ} (hf:A.Develops p f) {g:C→B} (gc:Continuous g):A.Develops (p ∘ g) (f ∘ g):=
  fun i x hx=>gc.continuousAt.eventually (hf i (g x) hx)

theorem development_difference {B:Type*} [TopologicalSpace B] [PreconnectedSpace B]
    {p:B→M} {f g:B→ℂ} (hf:A.Develops p f) (hg:A.Develops p g) (s t:B):
    f t-f s=g t-g s:=by
  have constantDiff:IsLocallyConstant (fun z=>f z-g z):=by
    apply (IsLocallyConstant.tfae _).out 2 1 |>.mp
    intro x
    filter_upwards [hf (A.index (p x)) x (A.cover (p x)),hg (A.index (p x)) x (A.cover (p x))] with y b c
    linear_combination b-c
  have h:=constantDiff.apply_eq_of_preconnectedSpace t s
  change f t-g t=f s-g s at h
  linear_combination h

/-- Increment of the developed primitive along a continuous path; the
parameter ranges over the real line so compact segments can be freely
concatenated and reversed. -/
def pathIncrement (p:C(ℝ,M)) (s t:ℝ):ℂ:=
  let f:=Classical.choose (A.exists_development p p.continuous 0)
  f t-f s

theorem increment_of_development (p:C(ℝ,M)) {f:ℝ→ℂ} (hf:A.Develops p f) (s t:ℝ):
    A.pathIncrement p s t=f t-f s:=
  A.development_difference (Classical.choose_spec (A.exists_development p p.continuous 0)) hf s t

theorem increment_add (p:C(ℝ,M)) (s t u:ℝ):
    A.pathIncrement p s t+A.pathIncrement p t u=A.pathIncrement p s u:=by
  simp only [pathIncrement]
  ring

theorem increment_reverse (p:C(ℝ,M)) (s t:ℝ):A.pathIncrement p t s= -A.pathIncrement p s t:=by
  simp only [pathIncrement]
  ring

theorem increment_reparam (p:C(ℝ,M)) (g:C(ℝ,ℝ)) (s t:ℝ):
    A.pathIncrement (p.comp g) s t=A.pathIncrement p (g s) (g t):=by
  obtain ⟨f,hf⟩:=A.exists_development p p.continuous 0
  rw [A.increment_of_development p hf,A.increment_of_development (p.comp g) (A.development_comp hf g.continuous)]
  rfl

/-- Free homotopy invariance for loops, without differentiability of the
actual homotopy or of its coordinate description. -/
theorem increment_free_homotopy (H:C(ℝ×ℝ,M)) (a b s t:ℝ)
    (closed:∀ u,H (u,s)=H (u,t)):
    A.pathIncrement (H.comp ⟨fun v=>(a,v),continuous_const.prodMk continuous_id⟩) s t=
    A.pathIncrement (H.comp ⟨fun v=>(b,v),continuous_const.prodMk continuous_id⟩) s t:=by
  obtain ⟨f,hf⟩:=A.exists_development H H.continuous (a,s)
  let R (u:ℝ):C(ℝ,ℝ×ℝ):=⟨fun v=>(u,v),continuous_const.prodMk continuous_id⟩
  let C₀ (v:ℝ):C(ℝ,ℝ×ℝ):=⟨fun u=>(u,v),continuous_id.prodMk continuous_const⟩
  have e:H.comp (C₀ s)=H.comp (C₀ t):=ContinuousMap.ext closed
  have left:=A.increment_of_development (H.comp (C₀ s)) (A.development_comp hf (C₀ s).continuous) a b
  have right:=A.increment_of_development (H.comp (C₀ t)) (A.development_comp hf (C₀ t).continuous) a b
  rw [e] at left
  have side:=left.symm.trans right
  change f (b,s)-f (a,s)=f (b,t)-f (a,t) at side
  change A.pathIncrement (H.comp (R a)) s t=A.pathIncrement (H.comp (R b)) s t
  rw [A.increment_of_development _ (A.development_comp hf (R a).continuous),
    A.increment_of_development _ (A.development_comp hf (R b).continuous)]
  change f (a,t)-f (a,s)=f (b,t)-f (b,s)
  linear_combination side
end LocalComplexPrimitiveSystem
end
end TwoAxisHelicoid.Paper
