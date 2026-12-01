import TwoAxisHelicoid.LocalGlobalReflectionSides
import TwoAxisHelicoid.RoundTorusDiskSides
import TwoAxisHelicoid.ProvedPlanarSchoenflies

/-! A reflection fixed circle with an actual local side exchange cannot be
contained in a plane chart of a torus. The obstruction is the different
fundamental groups of the two sides of a chart disk. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Topology Function Filter
open scoped Topology

theorem torus_round_reflection_impossible (L : PeriodPair)
    (f : PeriodTorus L ≃ₜ PeriodTorus L) (involutive : Involutive f)
    (j : ℂ → PeriodTorus L) (embedding : IsOpenEmbedding j)
    (fixed : ∀ q, f q=q ↔ q∈j '' sphere (0 : ℂ) 1)
    {p : PeriodTorus L} (onCircle : p∈j '' sphere (0 : ℂ) 1)
    (U A B : Set (PeriodTorus L)) (neighborhood : U∈𝓝 p)
    (connected : IsPreconnected A)
    (partition : U\(j '' sphere (0 : ℂ) 1)=A∪B) (swap : f '' A=B) : False := by
  obtain ⟨openD,openE,connectedD,connectedE,disjoint,complement,simply,notSimply,boundary⟩ :=
    round_torus_chart_disk_sides L j embedding
  obtain ⟨swapped,_⟩ := local_reflection_swaps_global_sides f involutive
    (j '' sphere (0 : ℂ) 1) (j '' ball (0 : ℂ) 1) (j '' closedBall (0 : ℂ) 1)ᶜ
    fixed openD openE connectedD connectedE disjoint complement
    (boundary p onCircle).1 (boundary p onCircle).2 U A B neighborhood connected partition swap
  let H := (f.isEmbedding.homeomorphImage (j '' ball (0 : ℂ) 1)).trans
    (Homeomorph.setCongr swapped)
  exact notSimply (H.toHomotopyEquiv.simplyConnectedSpace_iff.mp simply)

/-- In particular an actual locally reflecting fixed circle on a torus
has no realization inside one open plane chart. No conformal atlas occurs. -/
theorem torus_reflection_circle_not_in_plane_chart (L : PeriodPair)
    (f : PeriodTorus L ≃ₜ PeriodTorus L) (involutive : Involutive f)
    (j : ℂ → PeriodTorus L) (chart : IsOpenEmbedding j)
    (γ : sphere (0 : ℂ) 1 → ℂ) (embedding : IsEmbedding γ)
    (fixed : ∀ q, f q=q ↔ q∈j '' range γ)
    {p : PeriodTorus L} (onCircle : p∈j '' range γ)
    (U A B : Set (PeriodTorus L)) (neighborhood : U∈𝓝 p)
    (connected : IsPreconnected A)
    (partition : U\(j '' range γ)=A∪B) (swap : f '' A=B) : False := by
  obtain ⟨T,round⟩ := proved_planar_schoenflies γ embedding
  let k := j ∘ T.symm
  have back : T.symm '' sphere (0 : ℂ) 1=range γ := by
    have h := congrArg (fun S : Set ℂ => T.symm '' S) round
    simpa only [image_image,Homeomorph.symm_apply_apply,image_id'] using h.symm
  have equal : k '' sphere (0 : ℂ) 1=j '' range γ := by
    change (j ∘ T.symm) '' sphere (0 : ℂ) 1=_
    rw [image_comp,back]
  exact torus_round_reflection_impossible L f involutive k
    (chart.comp T.symm.isOpenEmbedding)
    (fun q => by simpa only [equal] using fixed q)
    (equal.symm ▸ onCircle) U A B neighborhood connected
    (by simpa only [equal] using partition) swap

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_reflection_circle_not_in_plane_chart
