import TwoAxisHelicoid.PaperSpinJetSeparationOpen

noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Function Complex Set Filter
open scoped Topology

/-- Polynomial coefficient vectors and split Laurent coordinates are linearly
isomorphic; this supplies ordinary normed coordinate space for the incidence proof. -/
def finiteSpinTaylorToSplit (n : ℕ) : (Fin (n+n)→ℂ) ≃ₗ[ℂ] SpinJetSide n × Module.Dual ℂ (SpinJetSide n) := by
  let extend : (Fin (n+n)→ℂ) →ₗ[ℂ] (ℕ→ℂ) :=
    {toFun := fun v k=>if h : k<n+n then v ⟨k,h⟩ else 0
     map_add' := by intro a b; funext k; by_cases h : k<n+n <;> simp [h]
     map_smul' := by intro a b; funext k; by_cases h : k<n+n <;> simp [h]}
  let J := (splitLaurentJetLinear n).comp extend
  have inj : Injective J := by
    intro v w eq
    have zero : J (v-w)=0 := by rw [map_sub,eq,sub_self]
    have coeff := (splitLaurentJet_eq_zero_iff n (extend (v-w))).mp zero
    funext k
    have hk := coeff k.val k.isLt
    change (if h : k.val<n+n then (v-w) ⟨k.val,h⟩ else 0)=0 at hk
    rw [dite_eq_left k.isLt] at hk
    exact sub_eq_zero.mp hk
  have dim : finrank ℂ (Fin (n+n)→ℂ) = finrank ℂ (SpinJetSide n × Module.Dual ℂ (SpinJetSide n)) := by
    simp [SpinJetSide,finrank_prod,Subspace.dual_finrank_eq]
  exact LinearEquiv.ofBijective J ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

theorem finiteSpinTaylorToSplit_truncation (n : ℕ) (b : ℕ→ℂ) :
    finiteSpinTaylorToSplit n (fun k=>b k.val)=splitLaurentJet n b := by
  apply Prod.ext
  · funext i
    change (if h : n+i.val<n+n then b (⟨n+i.val,h⟩ : Fin (n+n)).val else 0)=b (n+i.val)
    rw [dite_eq_left (by have := i.isLt; omega)]
  · apply LinearMap.ext
    intro x
    change (∑ i : Fin n,(if h : n-1-i.val<n+n then b (⟨n-1-i.val,h⟩ : Fin (n+n)).val else 0)*x i) = ∑ i : Fin n,b (n-1-i.val)*x i
    apply Finset.sum_congr rfl
    intro i _
    rw [dite_eq_left (by have := i.isLt; omega)]

variable {P I : Type*} [TopologicalSpace P] (G : SpinVaryingChartSystem P I)

/-- The plane of ordinary Taylor coefficients is the actual image of global
holomorphic coefficient sections, with all their transition identities. -/
def SpinVaryingChartSystem.FiniteTaylorPlane (t : P) (mark : I) (origin : (0:ℂ)∈G.domain mark) (N : ℕ) :
    Submodule ℂ (Fin N→ℂ) where
  carrier := {v | (t,v)∈G.JetIncidence mark N}
  zero_mem' := by
    refine ⟨fun _ _=>0,⟨fun _ _ _=>analyticAt_const,by simp⟩,?_⟩
    intro m
    simp [spinTaylorCoefficient]
  add_mem' := by
    rintro v w ⟨s,hs,hv⟩ ⟨b,hb,hw⟩
    refine ⟨fun i=>s i+b i,⟨fun i z h=>(hs.1 i z h).add (hb.1 i z h),?_⟩,?_⟩
    · intro i j z hz
      simp only [Pi.add_apply,hs.2 i j z hz,hb.2 i j z hz,mul_add]
    · intro m
      change spinTaylorCoefficient (s mark+b mark) m.val=v m+w m
      simp only at hv hw
      rw [←hv m,←hw m]
      unfold spinTaylorCoefficient
      rw [iteratedDeriv_add (hs.1 mark _ origin).contDiffAt (hb.1 mark _ origin).contDiffAt,add_div]
  smul_mem' := by
    rintro a v ⟨s,hs,hv⟩
    refine ⟨fun i z=>a*s i z,G.scale hs a,?_⟩
    intro m
    rw [spinTaylorCoefficient_const_mul,hv m]
    rfl

def SpinVaryingChartSystem.LaurentPlane (t : P) (mark : I) (origin : (0:ℂ)∈G.domain mark) (n : ℕ) :
    Submodule ℂ (SpinJetSide n×Module.Dual ℂ (SpinJetSide n)) :=
  (G.FiniteTaylorPlane t mark origin (n+n)).map (finiteSpinTaylorToSplit n).toLinearMap

theorem spinVaryingCharts_laurent_plane_mem (t : P) (mark : I) (origin : (0:ℂ)∈G.domain mark) (n : ℕ) (z) :
    z∈G.LaurentPlane t mark origin n ↔
      ∃ f,G.Coefficients t f ∧ splitLaurentJet n (spinTaylorCoefficient (f mark))=z := by
  constructor
  · rintro ⟨v,⟨f,sec,hv⟩,rfl⟩
    refine ⟨f,sec,?_⟩
    rw [←finiteSpinTaylorToSplit_truncation]
    exact congrArg (finiteSpinTaylorToSplit n) (funext hv)
  · rintro ⟨f,sec,rfl⟩
    exact ⟨fun m=>spinTaylorCoefficient (f mark) m.val,⟨f,sec,fun _=>rfl⟩,finiteSpinTaylorToSplit_truncation _ _⟩

/-- Parity of the actual intersection along analytic chart families, using the
scalar residue sum in the given coordinates and central-fiber jet separation. -/
theorem spinVaryingCharts_laurent_intersection_parity [Finite I] (K : I → Set ℂ)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆G.domain i) (mark : I)
    (origin : (0:ℂ)∈G.domain mark) {C : ℝ} (positive : 0<C) (covers : ∀ t,G.CoreCover K C t)
    (n : ℕ) (inj : ∀ p,G.JetSeparates mark (n+n) p)
    (dim : ∀ p,finrank ℂ (G.LaurentPlane p mark origin n)=n)
    (residues : ∀ t f g,G.Coefficients t f → G.Coefficients t g →
      ∑ k ∈ Finset.range (n+n),spinTaylorCoefficient (f mark) k*spinTaylorCoefficient (g mark) (n+n-1-k)=0)
    (L : Submodule ℂ (SpinJetSide n×Module.Dual ℂ (SpinJetSide n)))
    (orth : ∀ z,z∈L ↔ ∀ w∈L,z.2 w.1+w.2 z.1=0) :
    IsLocallyConstant (fun t=>finrank ℂ (L ⊓ G.LaurentPlane t mark origin n : Submodule ℂ _)%2) := by
  apply spinJetPlane_closed_incidence_local_parity (finiteSpinTaylorToSplit n).symm
    (fun t=>G.LaurentPlane t mark origin n) (by simpa [SpinJetSide] using dim) _ _ L orth
  · intro t z hz w hw
    obtain ⟨f,hf,rfl⟩ := (spinVaryingCharts_laurent_plane_mem G t mark origin n z).mp hz
    obtain ⟨g,hg,rfl⟩ := (spinVaryingCharts_laurent_plane_mem G t mark origin n w).mp hw
    rw [←splitLaurentJet_pair]
    exact residues t f g hf hg
  · change IsClosed {x : P×(Fin (n+n)→ℂ) | finiteSpinTaylorToSplit n x.2∈G.LaurentPlane x.1 mark origin n}
    have equal : {x : P×(Fin (n+n)→ℂ) | finiteSpinTaylorToSplit n x.2∈G.LaurentPlane x.1 mark origin n} =
        G.JetIncidence mark (n+n) := by
      ext x
      change finiteSpinTaylorToSplit n x.2∈(G.FiniteTaylorPlane x.1 mark origin (n+n)).map _ ↔ _
      rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
      rfl
    rw [equal]
    exact spinVaryingCharts_closed_jet_incidence G K compact inside mark origin positive covers (n+n) inj

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finiteSpinTaylorToSplit
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_laurent_plane_mem
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_laurent_intersection_parity

