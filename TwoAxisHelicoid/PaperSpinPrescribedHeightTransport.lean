import TwoAxisHelicoid.PaperSpinLocalizedHeightGerm
import TwoAxisHelicoid.PaperSpinIntegrateHeightGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y]

/-- Realize an exact height increment with prescribed spatial weight. The
compact set may contain critical points off the support of that weight. -/
theorem spin_prescribed_height_translation {f k:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    (sk:ContMDiff Rplane 𝓘(ℝ) ∞ k) {Q:Set Y} (cq:IsCompact Q)
    (reg:∀y∈Q ∩ tsupport k,spinSurfaceRegularAt f y) :
    ∃ (T:PartialDiffeomorph PI PI (Y×ℝ) (Y×ℝ) ∞) (δ:ℝ), 0<δ ∧
      Q ×ˢ Ioo (-δ) δ ⊆ T.source ∩ T.target ∧ (∀y,T (y,0)=(y,0)) ∧
      ∀p∈T.source,(T p).2=p.2 ∧ f (T p).1=f p.1+k p.1*p.2 := by
  obtain ⟨b,W,_,_,one,_,base,_,around⟩:=spin_localized_height_germ sf (cq.inter_right (isClosed_tsupport k)) isOpen_univ (subset_univ _) reg
  let t (p:Y×ℝ):=(p.1,k p.1*p.2)
  let V (p:Y×ℝ):=((W (t p)).1,p.2)
  have st:ContMDiff PI PI ∞ t := contMDiff_fst.prodMk ((sk.comp contMDiff_fst).mul contMDiff_snd)
  have zt (y:Y):t (y,0)=(y,0) := by simp [t]
  apply spin_uniform_tube_of_weighted_motion V cq (by intro y;simp [V,zt,base]) (fun _=>rfl)
  intro y yq
  have eq:∀ᶠ x in 𝓝 y,b x*k x=k x := by
    by_cases ys:y∈tsupport k
    · filter_upwards [one y ⟨yq,ys⟩] with x ex
      simp [ex]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ys] with x ex
      simp [ex]
  have to0:Tendsto t (𝓝 (y,(0:ℝ))) (𝓝 (y,0)) := by simpa only [zt] using (st.continuous.continuousAt (x:=(y,(0:ℝ)))).tendsto
  filter_upwards [to0.eventually (around y),(continuousAt_fst (p:=(y,(0:ℝ)))).tendsto.eventually (p:=fun x=>b x*k x=k x) eq] with p m e
  refine ⟨((m.1.comp p st.contMDiffAt).fst.prodMk contMDiffAt_snd),?_⟩
  change f (W (t p)).1=_
  rw [m.2]
  change f p.1+b p.1*(k p.1*p.2)=_
  rw [←mul_assoc,e]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_prescribed_height_translation
