import TwoAxisHelicoid.PaperContinuousLocalPrimitivePeriods
import Mathlib.Topology.UnitInterval
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology
noncomputable section
namespace LocalComplexPrimitiveSystem
variable {M ι:Type*} [TopologicalSpace M] (A:LocalComplexPrimitiveSystem M ι)

def clampToUnitInterval : C(ℝ,unitInterval):=⟨Set.projIcc 0 1 zero_le_one,continuous_projIcc⟩

theorem exists_unit_interval_development (p:C(unitInterval,M)):
    ∃ f:unitInterval→ℂ,A.Develops p f:=by
  let c:=clampToUnitInterval
  obtain ⟨f,hf⟩:=A.exists_development (p.comp c) (p.comp c).continuous 0
  refine ⟨f ∘ Subtype.val,?_⟩
  intro j x hx
  have eq (u:unitInterval):c (u:ℝ)=u:=Set.projIcc_val zero_le_one u
  have inside:(p.comp c) (x:ℝ)∈A.domain j:=by simpa only [ContinuousMap.comp_apply,eq] using hx
  have h:=continuous_subtype_val.continuousAt.tendsto.eventually (hf j (x:ℝ) inside)
  simpa only [Function.comp_apply,ContinuousMap.comp_apply,eq] using h

/-- If opposite edges describe the same two paths, the perimeter pulls
back every closed one-form to a globally exact form, even at its corners.
The two edge primitives add because the corner graph is commutative
after passage to an additive period. -/
theorem perimeter_development {B:Type*} [TopologicalSpace B]
    (p:B→M) (x y:C(B,unitInterval)) (h v:C(unitInterval,M))
    (boundary:∀ b,x b=0 ∨ x b=1 ∨ y b=0 ∨ y b=1)
    (horizontal:∀ b,y b=0 ∨ y b=1→p b=h (x b))
    (vertical:∀ b,x b=0 ∨ x b=1→p b=v (y b)):
    ∃ f g:unitInterval→ℂ,A.Develops p (fun b=>f (x b)+g (y b)):=by
  obtain ⟨f,hf⟩:=A.exists_unit_interval_development h
  obtain ⟨g,hg⟩:=A.exists_unit_interval_development v
  refine ⟨f,g,?_⟩
  intro i b inside
  let E:=fun z:B=>f (x z)+g (y z)-A.primitive i (p z)
  have hor (t:unitInterval) (endpt:t=0∨t=1):∀ᶠ z in 𝓝 b,y z=t→E z=E b:=by
    by_cases byv:y b=t
    · have atb:=horizontal b (by rwa [byv])
      have valid:h (x b)∈A.domain i:=atb ▸ inside
      filter_upwards [x.continuous.continuousAt.tendsto.eventually (hf i (x b) valid)] with z hz zy
      have atz:=horizontal z (by rwa [zy])
      dsimp only [E]
      rw [atz,atb,zy,byv]
      linear_combination hz
    · filter_upwards [(isClosed_eq y.continuous continuous_const).isOpen_compl.mem_nhds byv] with z hz eq
      exact (hz eq).elim
  have ver (t:unitInterval) (endpt:t=0∨t=1):∀ᶠ z in 𝓝 b,x z=t→E z=E b:=by
    by_cases bxx:x b=t
    · have atb:=vertical b (by rwa [bxx])
      have valid:v (y b)∈A.domain i:=atb ▸ inside
      filter_upwards [y.continuous.continuousAt.tendsto.eventually (hg i (y b) valid)] with z hz zx
      have atz:=vertical z (by rwa [zx])
      dsimp only [E]
      rw [atz,atb,zx,bxx]
      linear_combination hz
    · filter_upwards [(isClosed_eq x.continuous continuous_const).isOpen_compl.mem_nhds bxx] with z hz eq
      exact (hz eq).elim
  filter_upwards [hor 0 (Or.inl rfl),hor 1 (Or.inr rfl),ver 0 (Or.inl rfl),ver 1 (Or.inr rfl)] with z h0 h1 v0 v1
  exact (boundary z).elim v0 (fun alt=>alt.elim v1 (fun alt=>alt.elim h0 h1))
end LocalComplexPrimitiveSystem
end
end TwoAxisHelicoid.Paper
