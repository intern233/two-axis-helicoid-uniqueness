import TwoAxisHelicoid.PaperConnectedPhysicalHeightGap
import Mathlib.Topology.Connected.LocallyConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- An interval of actual leaf heights with both extreme-plane properties
is a full component of the complement of the exceptional heights. Its
spatial boundary consists of the entire planes at the finite endpoints. -/
theorem height_component_and_spatial_boundary_of_extreme_planes
    {Y:Type*} [TopologicalSpace Y] {E:Set Y} {h:Y→ℝ} {x:Y} {J:Set ℝ}
    (con:IsPreconnected E) (ch:Continuous h) (xx:x∈E) (jc:IsClosed J)
    (avoids:∀y∈E,h y∉J) (closedIn:∀y∈closure E,h y∉J → y∈E)
    (top:∀B:ℝ,(∀y∈E,h y≤B) → ∃t∈J,t≤B ∧ (∀y∈E,h y<t) ∧ {z:Y|h z=t} ⊆ closure E)
    (bot:∀B:ℝ,(∀y∈E,B≤h y) → ∃t∈J,B≤t ∧ (∀y∈E,t<h y) ∧ {z:Y|h z=t} ⊆ closure E) :
    let K:=connectedComponentIn Jᶜ (h x)
    h '' E = K ∧ closure E = E ∪ h ⁻¹' frontier K := by
  let K:=connectedComponentIn Jᶜ (h x)
  let H:=h '' E
  have hc:IsPreconnected H:=con.image h ch.continuousOn
  have hx:h x∈H:=mem_image_of_mem _ xx
  have ksub:K⊆Jᶜ:=connectedComponentIn_subset _ _
  have sub:H⊆K:=hc.subset_connectedComponentIn hx (by rintro _ ⟨y,hy,rfl⟩;exact avoids y hy)
  have kx:=sub hx
  have kc:IsPreconnected K:=isPreconnected_connectedComponentIn
  have low (t:ℝ) (missing:t∉H) (lt:h x≤t):∀y∈E,h y≤t:=by
    intro y hy
    by_contra! beyond
    exact missing (hc.Icc_subset hx (mem_image_of_mem _ hy) ⟨lt,beyond.le⟩)
  have high (t:ℝ) (missing:t∉H) (lt:t≤h x):∀y∈E,t≤h y:=by
    intro y hy
    by_contra! beyond
    exact missing (hc.Icc_subset (mem_image_of_mem _ hy) hx ⟨beyond.le,lt⟩)
  have eq:H=K:=by
    apply Subset.antisymm sub
    intro t tk
    by_contra absent
    rcases le_total (h x) t with up|dn
    · obtain ⟨b,bj,bt,below,_⟩:=top t (low t absent up)
      exact ksub (kc.Icc_subset kx tk ⟨(below x xx).le,bt⟩) bj
    · obtain ⟨b,bj,bt,above,_⟩:=bot t (high t absent dn)
      exact ksub (kc.Icc_subset tk kx ⟨bt,(above x xx).le⟩) bj
  refine ⟨eq,Subset.antisymm ?_ (union_subset subset_closure ?_)⟩
  · intro z cl
    by_cases present:z∈E
    · exact Or.inl present
    right
    have zh:h z∈closure H:=mem_closure_image ch.continuousAt cl
    change h z∈frontier K
    refine ⟨by rwa [←eq],?_⟩
    intro int
    exact present (closedIn z cl (ksub (interior_subset int)))
  · intro z front
    have op:IsOpen K:=jc.isOpen_compl.connectedComponentIn
    have outside:h z∉H:=fun inH=>front.2 ((op.interior_eq).symm ▸ (eq ▸ inH : h z∈K))
    have cl:h z∈closure H:=(eq.symm ▸ front.1 : h z∈closure H)
    rcases le_total (h x) (h z) with up|dn
    · obtain ⟨b,_,le,below,plane⟩:=top _ (low _ outside up)
      have bound:closure H⊆Iic b:=closure_minimal (by rintro _ ⟨y,hy,rfl⟩;exact (below y hy).le) isClosed_Iic
      exact plane (le_antisymm (bound cl) le)
    · obtain ⟨b,_,le,above,plane⟩:=bot _ (high _ outside dn)
      have bound:closure H⊆Ici b:=closure_minimal (by rintro _ ⟨y,hy,rfl⟩;exact (above y hy).le) isClosed_Ici
      exact plane (le_antisymm le (bound cl))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.height_component_and_spatial_boundary_of_extreme_planes
