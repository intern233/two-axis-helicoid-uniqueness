import TwoAxisHelicoid.PaperInducedSchwarz
import TwoAxisHelicoid.CompactifiedAntiholomorphicInvolution
import TwoAxisHelicoid.AntiholomorphicComposition

/-! Definition-Lemma5.1 in its stated compactification setup: the
original induced atlas is arbitrary, and E is the actual holomorphic
end coordinate from that setup. All extension and fixed-set conclusions
are proved, not inserted as a compactification assumption. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

theorem paper_coordinate_horizontal_fixed (x : E3) :
    halfTurnX (WithLp.ofLp x)=WithLp.ofLp x ↔ x∈x1Axis := by
  constructor
  · intro h
    have h1:=congrFun h 1
    have h2:=congrFun h 2
    have z1 : x 1=0 := by change -x 1=x 1 at h1;linarith
    have z2 : x 2=0 := by change -x 2=x 2 at h2;linarith
    exact ⟨x 0,by ext j;fin_cases j <;> simp [z1,z2]⟩
  · rintro ⟨t,rfl⟩
    ext j
    fin_cases j <;> simp [halfTurnX]

theorem paper_coordinate_vertical_fixed (x : E3) :
    halfTurnZ (WithLp.ofLp x)=WithLp.ofLp x ↔ x∈x3Axis := by
  constructor
  · intro h
    have h0:=congrFun h 0
    have h1:=congrFun h 1
    have z0 : x 0=0 := by change -x 0=x 0 at h0;linarith
    have z1 : x 1=0 := by change -x 1=x 1 at h1;linarith
    exact ⟨x 2,by ext j;fin_cases j <;> simp [z0,z1]⟩
  · rintro ⟨t,rfl⟩
    ext j
    fin_cases j <;> simp [halfTurnZ]

theorem paper_onePoint_reflection_fixed {M : Set E3}
    (f : M ≃ₜ M) (A : Set E3)
    (fixed : ∀ x : M,f x=x ↔ (x:E3)∈A) (q : OnePoint M) :
    f.onePointCongr q=q ↔ q=OnePoint.infty ∨ ∃ x : M,q=(x:OnePoint M) ∧ (x:E3)∈A := by
  cases q using OnePoint.rec with
  | infty => exact ⟨fun _ => Or.inl rfl,fun _ => rfl⟩
  | coe x =>
    constructor
    · intro eq
      exact Or.inr ⟨x,rfl,(fixed x).mp (OnePoint.coe_eq_coe.mp eq)⟩
    · rintro (bad | ⟨y,eq,hy⟩)
      · exact (OnePoint.coe_ne_infty x bad).elim
      · have xy : x=y := OnePoint.coe_eq_coe.mp eq
        subst y
        exact congrArg (OnePoint.some : M → OnePoint M) ((fixed x).mpr hy)

theorem paper_definition_lemma_5_1 {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    (horizontal : x1Axis⊆M) (vertical : x3Axis⊆M) :
    letI:=S
    ∀ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∃ f g : M ≃ₜ M,
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      let F:=f.onePointCongr
      let G:=g.onePointCongr
      AntiholomorphicInSurfaceCharts F ∧ AntiholomorphicInSurfaceCharts G ∧
      Function.Involutive F ∧ Function.Involutive G ∧
      F OnePoint.infty=OnePoint.infty ∧ G OnePoint.infty=OnePoint.infty ∧
      (∀ q,F (G q)=G (F q)) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (F ∘ G) ∧ Function.Involutive (F ∘ G) ∧
      (∀ q,F q=q ↔ q=OnePoint.infty ∨ ∃ x : M,q=(x:OnePoint M) ∧ (x:E3)∈x1Axis) ∧
      (∀ q,G q=q ↔ q=OnePoint.infty ∨ ∃ x : M,q=(x:OnePoint M) ∧ (x:E3)∈x3Axis) := by
  let _:=S
  let _:=hS.1
  intro E hE
  obtain ⟨f,g,af,ag,ivf,ivg,mf,mg,comm⟩ := paper_induced_schwarz hM hS normal unit horizontal vertical
  have horizontalFixed (x : M) : f x=x ↔ (x:E3)∈x1Axis := by
    rw [← paper_coordinate_horizontal_fixed,← mf]
    constructor
    · intro h
      exact congrArg (fun y : M => WithLp.ofLp (y:E3)) h
    · intro h
      exact Subtype.ext (congrArg coordinateToEuclidean h)
  have verticalFixed (x : M) : g x=x ↔ (x:E3)∈x3Axis := by
    rw [← paper_coordinate_vertical_fixed,← mg]
    constructor
    · intro h
      exact congrArg (fun y : M => WithLp.ofLp (y:E3)) h
    · intro h
      exact Subtype.ext (congrArg coordinateToEuclidean h)
  have aF:=compactified_antiholomorphic_involution E hE f ivf af
  have aG:=compactified_antiholomorphic_involution E hE g ivg ag
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E hE
  let F:=f.onePointCongr
  let G:=g.onePointCongr
  have iF : Function.Involutive F := by
    intro q
    cases q using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg (OnePoint.some : M → OnePoint M) (ivf x)
  have iG : Function.Involutive G := by
    intro q
    cases q using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg (OnePoint.some : M → OnePoint M) (ivg x)
  have commute (q : OnePoint M) : F (G q)=G (F q) := by
    cases q using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg (OnePoint.some : M → OnePoint M) (comm x)
  refine ⟨f,g,mf,mg,aF,aG,iF,iG,rfl,rfl,commute,
    aF.comp_contMDiff aG F.continuous G.continuous,?_,
    paper_onePoint_reflection_fixed f x1Axis horizontalFixed,
    paper_onePoint_reflection_fixed g x3Axis verticalFixed⟩
  intro q
  change F (G (F (G q)))=q
  rw [← commute,iF,iG]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_lemma_5_1
