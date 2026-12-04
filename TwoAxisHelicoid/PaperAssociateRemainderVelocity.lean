import TwoAxisHelicoid.PaperAssociateHeightLevelCrossing
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology

/-- The actual projected velocity along a horizontal Weierstrass level,
after dividing the spatial horizontal coordinates by their common scale. -/
def associateLogVelocity (k : ℝ) (L : ℂ) : ℝ×ℝ :=
  (-Real.sin L.im * ((1+k^2)*Real.cosh L.re),
   Real.cos L.im * ((1+k^2)*Real.cosh L.re))

def translatedLogVelocity (k : ℝ) (R : ℂ→ℂ) (d p : ℂ) (t : ℝ) : ℝ×ℝ :=
  associateLogVelocity k (⟨k*t,t⟩ + R (p/(1+p*d*(t:ℂ))))

/-- Reciprocal coordinates at a translated center have the exact formula
p/(1+pdt), valid also at p=0 by continuity. On every compact range of t,
mere continuity of the Gauss log remainder at the puncture yields uniformly
convergent physical velocities. -/
theorem translated_log_velocity_locally_uniform {ι : Type*} {l : Filter ι}
    {p : ι→ℂ} (small : Tendsto p l (𝓝 0)) {R : ℂ→ℂ} (rc : ContinuousAt R 0)
    (r0 : R 0=0) (k : ℝ) (d : ℂ) :
    TendstoLocallyUniformly (fun i => translatedLogVelocity k R d (p i))
      (fun t => associateLogVelocity k ⟨k*t,t⟩) l := by
  have reg : Continuous (associateLogVelocity k) := by unfold associateLogVelocity; fun_prop
  have embed : Continuous (fun t : ℝ => (⟨k*t,t⟩:ℂ)) := by
    have h : Continuous (fun t : ℝ => ((k*t:ℝ):ℂ)+(t:ℂ)*I) := by fun_prop
    convert h using 1
    funext t
    apply Complex.ext <;> simp
  have joint (t : ℝ) : ContinuousAt
      (fun x : ℂ×ℝ => translatedLogVelocity k R d x.1 x.2) (0,t) := by
    let q := fun x : ℂ×ℝ => x.1/(1+x.1*d*(x.2:ℂ))
    have cq : ContinuousAt q (0,t) := by
      apply continuousAt_fst.div
      · fun_prop
      · simp
    have val : q (0,t)=0 := by simp [q]
    have rAt : ContinuousAt R (q (0,t)) := by rw [val]; exact rc
    have rr : ContinuousAt (R ∘ q) (0,t) := rAt.comp cq
    exact reg.continuousAt.comp ((embed.comp continuous_snd).continuousAt.add rr)
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let f := l ×ˢ 𝓝 t
  have par : Tendsto (fun q : ι×ℝ => (p q.1,q.2)) f (𝓝 ((0:ℂ),t)) :=
    (small.comp tendsto_fst).prodMk_nhds tendsto_snd
  have limit := (joint t).tendsto.comp par
  have zero : translatedLogVelocity k R d 0 t=associateLogVelocity k ⟨k*t,t⟩ := by
    simp [translatedLogVelocity,r0]
  rw [zero] at limit
  have pure : Continuous (fun x : ℝ => associateLogVelocity k ⟨k*x,x⟩) :=
    reg.comp embed
  exact ((pure.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds limit).mono_right (nhds_le_uniformity _)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.translated_log_velocity_locally_uniform
