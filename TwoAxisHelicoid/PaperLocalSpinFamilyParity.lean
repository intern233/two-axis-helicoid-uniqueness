import TwoAxisHelicoid.PaperOriginalSeparatingJetDimension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Function Complex Set Filter Metric
open scoped Topology

variable {P I R : Type*} [TopologicalSpace P] [TopologicalSpace R]

def SpinVaryingChartSystem.pullback (G : SpinVaryingChartSystem P I) (q : R→P) (hq : Continuous q) : SpinVaryingChartSystem R I where
  domain := G.domain
  open_domain := G.open_domain
  overlap t := G.overlap (q t)
  change t := G.change (q t)
  factor t := G.factor (q t)
  in_source t := G.in_source (q t)
  in_target t := G.in_target (q t)
  persistent t i j z h := hq.continuousAt.tendsto.eventually (G.persistent (q t) i j z h)
  change_continuous t i j z h := (G.change_continuous (q t) i j z h).comp hq.continuousAt
  factor_continuous t i j z h := (G.factor_continuous (q t) i j z h).comp hq.continuousAt

def regularSpinLaurentPlane (n : ℕ) :=
  LinearMap.ker (LinearMap.snd ℂ (SpinJetSide n) (Module.Dual ℂ (SpinJetSide n)))

theorem regularSpinLaurentPlane_selfOrth (n : ℕ) (z : SpinJetSide n ×Module.Dual ℂ (SpinJetSide n)) :
    z∈regularSpinLaurentPlane n ↔ ∀ w∈regularSpinLaurentPlane n,z.2 w.1+w.2 z.1=0 := by
  constructor
  · intro hz w hw
    change z.2=0 at hz
    change w.2=0 at hw
    simp [hz,hw]
  · intro h
    change z.2=0
    apply LinearMap.ext
    intro x
    simpa using h (x,0) rfl

/-- The separating pole order need only exist at the parameter in question.
Its openness and the closed plane incidence are obtained from Montel; the
linear chart is constructed by Witt reduction. -/
theorem spinCompactChartFamily_local_parity [Finite I]
    (G : ℕ→SpinVaryingChartSystem P I) (mark : I) (origin : ∀ n,(0:ℂ)∈(G n).domain mark)
    (K : ℕ→I→Set ℂ) (compact : ∀ n i,IsCompact (K n i)) (inside : ∀ n i,K n i⊆(G n).domain i)
    (C : ℕ→ℝ) (positive : ∀ n,0<C n) (covers : ∀ n t,(G n).CoreCover (K n) (C n) t)
    (d : P→ℕ) (eventual : ∀ t,∃ n,0<n ∧ (G n).JetSeparates mark (n+n) t)
    (fiber : ∀ n,0<n → ∀ t,(G n).JetSeparates mark (n+n) t →
      let F := (G n).LaurentPlane t mark (origin n) n
      finrank ℂ F=n ∧ (∀ z∈F,∀ w∈F,z.2 w.1+w.2 z.1=0) ∧
      d t=finrank ℂ (regularSpinLaurentPlane n ⊓ F : Submodule ℂ _)) :
    IsLocallyConstant (fun t=>d t%2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨n,hn,sep⟩ := eventual p
  let U := {t | (G n).JetSeparates mark (n+n) t}
  have op : IsOpen U := spinVaryingCharts_separating_jets_open (G n) (K n) (compact n) (inside n) mark
    (origin n) (positive n) (covers n) (n+n)
  let T := (G n).pullback (Subtype.val : U→P) continuous_subtype_val
  let S := fun x : U=>T.LaurentPlane x mark (origin n) n
  have source (x : U) : finrank ℂ (S x)=n ∧
      (∀ z∈S x,∀ w∈S x,z.2 w.1+w.2 z.1=0) ∧
      d x.val=finrank ℂ (regularSpinLaurentPlane n ⊓ S x : Submodule ℂ _) := fiber n hn x x.property
  have plane : IsLocallyConstant (fun x : U=>finrank ℂ (regularSpinLaurentPlane n ⊓ S x : Submodule ℂ _)%2) := by
    apply spinJetPlane_closed_incidence_local_parity (finiteSpinTaylorToSplit n).symm S
      (fun t=>by simpa [SpinJetSide] using (source t).1) (fun t=>(source t).2.1) _ _ (regularSpinLaurentPlane_selfOrth n)
    have equality : {x : U×(Fin (n+n)→ℂ) | (finiteSpinTaylorToSplit n).symm.symm x.2∈S x.1} =
        T.JetIncidence mark (n+n) := by
      ext x
      change finiteSpinTaylorToSplit n x.2∈(T.FiniteTaylorPlane x.1 mark (origin n) (n+n)).map _ ↔ _
      rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
      rfl
    rw [equality]
    exact spinVaryingCharts_closed_jet_incidence T (K n) (compact n) (inside n) mark (origin n) (positive n)
      (fun t=>covers n t.val) (n+n) fun t=>t.property
  let u : U := ⟨p,sep⟩
  rw [IsLocallyConstant.iff_eventually_eq] at plane
  have near := plane u
  have eq : ∀ᶠ x in (𝓝 u).map (Subtype.val : U→P),d x%2=d p%2 := by
    change ∀ᶠ x in 𝓝 u,d x.val%2=d p%2
    filter_upwards [near] with x hx
    exact (congrArg (·%2) (source x).2.2).trans (hx.trans (congrArg (·%2) (source u).2.2).symm)
  rwa [map_nhds_subtype_val,op.nhdsWithin_eq u.property] at eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regularSpinLaurentPlane_selfOrth
#print axioms TwoAxisHelicoid.Paper.spinCompactChartFamily_local_parity

