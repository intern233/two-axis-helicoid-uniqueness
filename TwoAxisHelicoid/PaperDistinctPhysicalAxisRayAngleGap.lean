import TwoAxisHelicoid.PaperTwoAxisIdealSectorsInComponents
import TwoAxisHelicoid.PaperOriginalBoundedLengthPathsRetainIdealAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff ENNReal NNReal unitInterval

/-- The four signed rays of the two original normalized physical axes. -/
def physicalAxisRay (i:Fin 4) (t:ℝ) : E3 :=
  ![coordinateToEuclidean ![t,0,0],coordinateToEuclidean ![-t,0,0],
    coordinateToEuclidean ![0,0,t],coordinateToEuclidean ![0,0,-t]] i

/-- Every normalized physical ray has an ideal label, and the labels distinguish all four rays. -/
theorem physical_axis_rays_have_injective_ideal_labels
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) →
    (∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K) →
    ∃(lines:Fin 4→ℝ→M)(ends:Fin 4→RoundEndIdealCircle r),
      (∀i t,(lines i t:E3)=physicalAxisRay i t) ∧
      (∀i,Tendsto (fun t=>d (lines i t)) atTop (𝓝 (ends i:ℂ))) ∧ Injective ends:=by
  let _:=S
  intro d r R rp rr atlas core target atR escape
  obtain ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,a,b,c,e,f,g⟩:=
    actual_two_axes_four_distinct_ideal_endpoints hm normal hS ax az d rp rr atlas core target atR escape
  let lines:Fin 4→ℝ→M:=![X,fun t=>X (-t),Z,fun t=>Z (-t)]
  let ends:Fin 4→RoundEndIdealCircle r:=![xp,xn,zp,zn]
  have mv(i:Fin 4)(t:ℝ):(lines i t:E3)=physicalAxisRay i t:=by
    fin_cases i
    · exact px t
    · exact px (-t)
    · exact pz t
    · exact pz (-t)
  have limits(i:Fin 4):Tendsto (fun t=>d (lines i t)) atTop (𝓝 (ends i:ℂ)):=by
    fin_cases i
    · exact lxp
    · exact lxn
    · exact lzp
    · exact lzn
  have inj:Injective ends:=by
    intro i k
    fin_cases i <;> fin_cases k <;> simp_all [ends,ne_comm]
  exact ⟨lines,ends,mv,limits,inj⟩

/-- Two distinct signed physical rays have separated true angular
coordinates along their full tails, uniformly beyond a single radius. -/
theorem distinct_physical_axis_rays_separate_in_round_end
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) →
    (∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K) →
    ∀i k:Fin 4,i≠k→∃ε>0,∃T:ℝ,∀b≥T,∀c≥T,∀p q:M,
      (p:E3)=physicalAxisRay i b→(q:E3)=physicalAxisRay k c→ε≤dist (d p) (d q):=by
  let _:=S
  intro d r R rp rr atlas core target atR escape
  obtain ⟨lines,ends,mv,limits,inj⟩:=physical_axis_rays_have_injective_ideal_labels hm normal hS ax az
    d rp rr atlas core target atR escape
  intro i k ik
  let u:ℂ:=ends i
  let v:ℂ:=ends k
  have sep:u≠v:=fun eq=>ik (inj (Subtype.ext eq))
  let ε:=dist u v/4
  have ep:0<ε:=div_pos (dist_pos.mpr sep) (by norm_num)
  obtain ⟨T,tail⟩:=eventually_atTop.mp (((limits i).eventually (ball_mem_nhds u ep)).and
    ((limits k).eventually (ball_mem_nhds v ep)))
  refine ⟨ε,ep,T,?_⟩
  intro t ht w hw p q hp hq
  obtain rfl:p=lines i t:=Subtype.ext (hp.trans (mv i t).symm)
  obtain rfl:q=lines k w:=Subtype.ext (hq.trans (mv k w).symm)
  have h₁:dist (d (lines i t)) u<ε:=(tail t ht).1
  have h₂:dist (d (lines k w)) v<ε:=(tail w hw).2
  have h:=dist_triangle4 u (d (lines i t)) (d (lines k w)) v
  rw [dist_comm u (d (lines i t))] at h
  dsimp [ε] at *
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_physical_axis_rays_separate_in_round_end
#print axioms TwoAxisHelicoid.Paper.physical_axis_rays_have_injective_ideal_labels
