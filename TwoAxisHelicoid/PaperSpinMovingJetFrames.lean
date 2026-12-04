import TwoAxisHelicoid.PaperSpinJetWittChart
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Function Filter
open scoped Topology

variable {P : Type*} [TopologicalSpace P]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "X" => V × Module.Dual ℂ V

/-- A fixed projection giving an isomorphism on one frame continues to do so
nearby, from scalar continuity of the frame and no topology on algebraic duals. -/
theorem spinFrame_projection_eventually_bijective {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (M : P → V →ₗ[ℂ] Z) (R : Z →ₗ[ℂ] V)
    (h : ∀ (f : Module.Dual ℂ Z) x,Continuous (fun t=>f (M t x)))
    (p : P) (hp : Injective (R.comp (M p))) : ∀ᶠ t in 𝓝 p, Bijective (R.comp (M t)) := by
  classical
  let b := Module.finBasis ℂ V
  let T := fun t => R.comp (M t)
  have mat : Continuous (fun t => LinearMap.toMatrix b b (T t)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [LinearMap.toMatrix_apply]
    exact h ((b.coord i).comp R) (b j)
  have scalar : Continuous (fun t=>(T t).det) := by
    simpa only [LinearMap.det_toMatrix] using mat.matrix_det
  have nz : (T p).det≠0 := fun hh => LinearMap.det_eq_zero_iff_ker_ne_bot.mp hh (LinearMap.ker_eq_bot.mpr hp)
  filter_upwards [scalar.continuousAt.eventually_ne nz] with t ht
  have inj : Injective (T t) := LinearMap.ker_eq_bot.mp (by
    by_contra hn
    exact ht (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

/-- Along continuous full-rank, isotropic frames, the intersection parity
with any fixed maximal self-orthogonal plane is locally constant. The proof
constructs its own transverse chart at each frame. -/
theorem spinMovingJetFrames_local_parity
    (M : P → V →ₗ[ℂ] X) (hinj : ∀ t, Injective (M t))
    (iso : ∀ t x y,(M t x).2 (M t y).1+(M t y).2 (M t x).1=0)
    (continuity : ∀ (f : Module.Dual ℂ X) x,Continuous (fun t=>f (M t x)))
    (L : Submodule ℂ X) (orth : ∀ z,z∈L ↔ ∀ w∈L,z.2 w.1+w.2 z.1=0) :
    IsLocallyConstant (fun t=>finrank ℂ (L ⊓ LinearMap.range (M t) : Submodule ℂ X)%2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  let F := LinearMap.range (M p)
  let e := LinearEquiv.ofInjective (M p) (hinj p)
  have dim : finrank ℂ F=finrank ℂ V := e.finrank_eq.symm
  have self := splitLaurentJet_selfOrth_of_half_finrank F (by
    rintro z ⟨x,rfl⟩ w ⟨y,rfl⟩
    exact iso p x y) dim
  obtain ⟨W,anchor,isom⟩ := spinJetWittChart F dim self
  let π := (LinearMap.fst ℂ F (Module.Dual ℂ F)).comp W.symm.toLinearMap
  let R := e.symm.toLinearMap.comp π
  have base (x : V) : R (M p x)=x := by
    have eq : W.symm (M p x)=(e x,0) := W.symm_apply_eq.mpr (anchor (e x)).symm
    change e.symm (W.symm (M p x)).1 = x
    rw [eq]
    exact e.symm_apply_apply x
  have hi : Injective (R.comp (M p)) := by
    intro x y eq
    exact (base x).symm.trans (eq.trans (base y))
  let A := L.comap W.toLinearMap
  have hA : ∀ z,z∈A ↔ ∀ w∈A,z.2 w.1+w.2 z.1=0 := by
    intro z
    change W z∈L ↔ _
    rw [orth]
    constructor
    · intro h w hw
      exact (isom z w).symm.trans (h (W w) hw)
    · intro h w hw
      obtain ⟨w,rfl⟩ := W.surjective w
      exact (isom z w).trans (h w hw)
  have localEq : ∀ᶠ t in 𝓝 p,finrank ℂ (L ⊓ LinearMap.range (M t) : Submodule ℂ X)%2 =
      finrank ℂ (A.map (LinearMap.fst ℂ F (Module.Dual ℂ F)))%2 := by
    filter_upwards [spinFrame_projection_eventually_bijective M R continuity p hi] with t ht
    let B := (LinearMap.range (M t)).comap W.toLinearMap
    let framed := W.symm.toLinearMap.comp (M t)
    have memB {w} : w∈B ↔ ∃ x,framed x=w := by
      change (∃ x,M t x=W w) ↔ _
      exact exists_congr fun x => W.symm_apply_eq.symm
    have isoB : ∀ z∈B,∀ w∈B,z.2 w.1+w.2 z.1=0 := by
      rintro z (hz : z∈B) w (hw : w∈B)
      obtain ⟨x,rfl⟩ := memB.mp hz
      obtain ⟨y,rfl⟩ := memB.mp hw
      rw [←isom]
      simpa [framed,splitLaurentResidueForm] using iso t x y
    have trans : Bijective (Prod.fst ∘ B.subtype) := by
      constructor
      · intro z w eq
        obtain ⟨x,hx⟩ := memB.mp z.property
        obtain ⟨y,hy⟩ := memB.mp w.property
        have fst : (framed x).1=(framed y).1 := hx ▸ hy ▸ eq
        have xy : x=y := ht.1 (congrArg e.symm fst)
        exact Subtype.ext (hx.symm.trans (xy ▸ hy))
      · intro u
        obtain ⟨x,hx⟩ := ht.2 (e.symm u)
        refine ⟨⟨framed x,memB.mpr ⟨x,rfl⟩⟩,e.symm.injective hx⟩
    have d := split_spin_jet_transverse_parity A B hA isoB trans
    let S := L ⊓ LinearMap.range (M t)
    have eq : S.map W.symm.toLinearMap = A⊓B := by
      rw [Submodule.map_equiv_eq_comap_symm]; rfl
    have rank := (Submodule.equivMapOfInjective W.symm.toLinearMap W.symm.injective S).finrank_eq
    rw [eq] at rank
    exact (congrArg (·%2) rank).trans d
  exact localEq.mono fun _ eq => eq.trans localEq.self_of_nhds.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFrame_projection_eventually_bijective
#print axioms TwoAxisHelicoid.Paper.spinMovingJetFrames_local_parity

