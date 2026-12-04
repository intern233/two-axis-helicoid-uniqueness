import TwoAxisHelicoid.PaperSpinSaddleSplitHomeomorph

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Manifold ContDiff

theorem spinClosedSurjection_eventually {P X:Type*} [TopologicalSpace P] [TopologicalSpace X] {q:P→X}
    (closed:IsClosedMap q) (onto:Surjective q) (x:X) (H:X→Prop)
    (near:∀p,q p=x → ∀ᶠ w in 𝓝 p,H (q w)) : ∀ᶠ y in 𝓝 x,H y := by
  have all:=closed.eventually_nhds_fiber (p:=fun w=>H (q w)) x (fun p hp=>near p hp)
  filter_upwards [all] with y hy
  obtain ⟨w,rfl⟩:=onto y
  exact hy w rfl

theorem spinSaddleOutside_near_arc {I:Type} {d:ℝ} (P:SpinMorseExteriorParameters I × Icc (-d) d→Prop)
    (n:Bool) (u:Icc (0:ℝ) 1) (t:Icc (-d) d)
    (near:∀ᶠ v in 𝓝 u,∀b:Icc (-d) d,P (Sum.inr (n,v),b)) :
    ∀ᶠ p in 𝓝 ((Sum.inr (n,u):SpinMorseExteriorParameters I),t),P p := by
  have inr:∀ᶠ p in 𝓝 (Sum.inr (n,u):SpinMorseExteriorParameters I),∀b:Icc (-d) d,P (p,b):=by
    rw [nhds_inr,eventually_map]
    have bool:∀ᶠ p:Bool × Icc (0:ℝ) 1 in 𝓝 (n,u),p.1=n:=continuous_fst.continuousAt (x:=(n,u)) ((isOpen_discrete ({n}:Set Bool)).mem_nhds (mem_singleton n))
    have vals:=(continuous_snd.continuousAt (x:=(n,u))).eventually near
    filter_upwards [bool,vals] with p hp hq
    rw [show p=(n,p.2) from Prod.ext hp rfl]
    exact hq
  filter_upwards [continuous_fst.continuousAt.eventually inr] with p hp
  exact hp p.2

theorem spinSaddleOutside_near_circle {I:Type} {d:ℝ} (P:SpinMorseExteriorParameters I × Icc (-d) d→Prop)
    (i:I) (u:OrientationCircle) (t:Icc (-d) d) (near:∀ᶠ v in 𝓝 u,∀b:Icc (-d) d,P (Sum.inl ⟨i,v⟩,b)) :
    ∀ᶠ p in 𝓝 ((Sum.inl ⟨i,u⟩:SpinMorseExteriorParameters I),t),P p := by
  have inl:∀ᶠ p in 𝓝 (Sum.inl ⟨i,u⟩:SpinMorseExteriorParameters I),∀b:Icc (-d) d,P (p,b):=by
    rw [nhds_inl,eventually_map,Sigma.nhds_mk,eventually_map]
    exact near
  filter_upwards [continuous_fst.continuousAt.eventually inl] with p hp
  exact hp p.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleOutside_near_arc
